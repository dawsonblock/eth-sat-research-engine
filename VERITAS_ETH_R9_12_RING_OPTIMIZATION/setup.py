"""Build the optional CPython extension alongside the portable reference."""
import os
from pathlib import Path

from setuptools import Extension, setup

boost = os.environ.get("BOOST_ROOT")
setup(ext_modules=[
    Extension(
        "veritas.research.manuscript._ring_cpp",
        ["src/veritas/research/manuscript/_ring_cpp.cpp"],
        language="c++",
        include_dirs=[str(Path(boost) / "include")] if boost else [],
        extra_compile_args=["/std:c++17"] if os.name == "nt" else ["-std=c++17"],
        optional=True,
    )
])
