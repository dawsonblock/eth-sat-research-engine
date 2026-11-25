// Exact multiplication in (Z/2^p)[X]/f for the manuscript coefficient ring.
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <limits>
#include <memory>
#include <vector>

namespace {
using boost::multiprecision::cpp_int;
using Word = std::uint64_t;
struct Decref { void operator()(PyObject* obj) const { Py_XDECREF(obj); } };
using Owned = std::unique_ptr<PyObject, Decref>;
struct PythonError {};

Word read_word(PyObject* value) {
    auto word = PyLong_AsUnsignedLongLongMask(value);
    if (PyErr_Occurred()) throw PythonError{};
    return word;
}

cpp_int read_wide(PyObject* value) {
    int overflow = 0;
    auto small = PyLong_AsLongLongAndOverflow(value, &overflow);
    if (PyErr_Occurred()) throw PythonError{};
    if (!overflow) return small;
    // Power-of-two conversion is exact for any Python integer size.
    Owned hex(PyNumber_ToBase(value, 16));
    if (!hex) throw PythonError{};
    const char* digits = PyUnicode_AsUTF8(hex.get());
    if (!digits) throw PythonError{};
    return *digits == '-' ? -cpp_int(digits + 1) : cpp_int(digits);
}

PyObject* write_value(Word value) { return PyLong_FromUnsignedLongLong(value); }
PyObject* write_value(const cpp_int& value) {
    if (value <= std::numeric_limits<Word>::max())
        return write_value(value.convert_to<Word>());
    auto digits = value.str(0, std::ios_base::hex);
    return PyLong_FromString(digits.data(), nullptr, 16);
}

template<class Integer, class Reader>
PyObject* multiply(PyObject* lhs, PyObject* rhs, PyObject* bits,
                   const Integer& mask, Reader read) {
    const auto degree = static_cast<std::size_t>(PyTuple_GET_SIZE(bits));
    std::vector<std::size_t> taps;
    std::vector<Integer> left(degree), right(degree), product(2 * degree - 1);
    for (std::size_t i = 0; i < degree; ++i) {
        auto bit = PyLong_AsLong(PyTuple_GET_ITEM(bits, i));
        if (PyErr_Occurred()) throw PythonError{};
        if (bit != 0 && bit != 1) {
            PyErr_SetString(PyExc_ValueError, "expected binary polynomial coefficients");
            throw PythonError{};
        }
        if (bit) taps.push_back(i);
        left[i] = read(PyTuple_GET_ITEM(lhs, i)) & mask;
        right[i] = read(PyTuple_GET_ITEM(rhs, i)) & mask;
    }

    for (std::size_t i = 0; i < degree; ++i) {
        if (left[i] == 0) continue;
        for (std::size_t j = 0; j < degree; ++j)
            product[i + j] += left[i] * right[j];
    }
    // f is monic. Replace each X^degree with minus its lower coefficients.
    // Unsigned wraparound in Word agrees with the target modulus for p <= 64.
    for (std::size_t k = product.size(); k-- > degree;) {
        Integer top = product[k] & mask;
        if (top == 0) continue;
        for (auto j : taps) product[k - degree + j] -= top;
    }

    Owned result(PyTuple_New(static_cast<Py_ssize_t>(degree)));
    if (!result) throw PythonError{};
    for (std::size_t i = 0; i < degree; ++i) {
        Integer reduced = product[i] & mask;
        PyObject* coeff = write_value(reduced);
        if (!coeff) throw PythonError{};
        PyTuple_SET_ITEM(result.get(), i, coeff);
    }
    return result.release();
}

PyObject* scalar_mul(PyObject*, PyObject* args) {
    PyObject *a, *b, *bits;
    Py_ssize_t p;
    if (!PyArg_ParseTuple(args, "O!O!O!n:scalar_mul", &PyTuple_Type, &a,
                          &PyTuple_Type, &b, &PyTuple_Type, &bits, &p))
        return nullptr;
    const auto degree = PyTuple_GET_SIZE(bits);
    if (p <= 0 || degree == 0 || PyTuple_GET_SIZE(a) != degree || PyTuple_GET_SIZE(b) != degree) {
        PyErr_SetString(PyExc_ValueError, "invalid coefficient ring dimensions");
        return nullptr;
    }
    try {
        if (p <= 64) {
            const Word mask = std::numeric_limits<Word>::max() >> (64 - p);
            return multiply(a, b, bits, mask, read_word);
        }
        const cpp_int mask = (cpp_int(1) << p) - 1;
        return multiply(a, b, bits, mask, read_wide);
    } catch (const PythonError&) {
        return nullptr;
    } catch (const std::bad_alloc&) {
        return PyErr_NoMemory();
    } catch (const std::exception& error) {
        PyErr_SetString(PyExc_RuntimeError, error.what());
        return nullptr;
    }
}
PyMethodDef methods[] = {
    {"scalar_mul", scalar_mul, METH_VARARGS, "Multiply extension-ring coefficient vectors exactly."},
    {nullptr, nullptr, 0, nullptr}
};
PyModuleDef module = {PyModuleDef_HEAD_INIT, "_ring_cpp", nullptr, -1, methods};
}
PyMODINIT_FUNC PyInit__ring_cpp() {
    Owned instance(PyModule_Create(&module));
    if (!instance || PyModule_AddStringConstant(instance.get(), "source_sha256",
                                                VERITAS_CPP_SOURCE_SHA256) < 0)
        return nullptr;
    return instance.release();
}
