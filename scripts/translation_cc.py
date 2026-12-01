#!/usr/bin/env python3
"""Forward the configured build to Clang and capture its actual compilation commands."""
import os
from pathlib import Path
import sys
import tempfile

cc = os.environ["TRANSLATION_CLANG"]
args = ["--target=" + os.environ["TRANSLATION_TARGET"],
        "-ffile-prefix-map=" + os.environ["TRANSLATION_SOURCE"] + "=/src", *sys.argv[1:]]
dest = os.environ.get("TRANSLATION_FRAGMENTS")
if dest and "-c" in args:
    fd, path = tempfile.mkstemp(suffix=".json", dir=Path(dest))
    os.close(fd)
    args = [*args, "-MJ", path]
os.execv(cc, [cc, *args])
