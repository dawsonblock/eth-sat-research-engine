"""Build the optional CPython extension alongside the portable reference."""
from hashlib import sha256
import os
from pathlib import Path

from setuptools import Extension, setup

boost = os.environ.get("BOOST_ROOT")
source = Path("src/veritas/research/manuscript/_ring_cpp.cpp")
source_digest = sha256(source.read_bytes()).hexdigest()
setup(ext_modules=[
    Extension(
        "veritas.research.manuscript._ring_cpp",
        [str(source)],
        define_macros=[("VERITAS_CPP_SOURCE_SHA256", f'"{source_digest}"')],
        language="c++",
        include_dirs=[str(Path(boost) / "include")] if boost else [],
        extra_compile_args=["/std:c++17"] if os.name == "nt" else ["-std=c++17"],
        optional=True,
    )
])
