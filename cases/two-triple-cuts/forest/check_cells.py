"""Regenerate the K51 cell caps used in both directions of the repair count."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ABSORPTION, HERE, write_avoidance_tables
sys.path.insert(0, str(HERE.parent))
from check_level_transfers import CAPS
from two_failure_price import CAPS as pair_caps

with tempfile.TemporaryDirectory() as work:
    os.chdir(work)
    cxx = os.environ.get("CXX", "c++")
    flags = ["-O3", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
    subprocess.run([cxx, "-std=c++17", *flags, str(ABSORPTION / "avoidance.cpp"), "-o", "avoidance"], check=True)
    write_avoidance_tables(51, None)
    shutil.copyfile(HERE / "region-prices.txt", "region-prices.txt")
    subprocess.run([cxx, "-std=c++20", *flags, str(HERE / "cell_bounds.cpp"), "-o", "cells"], check=True)
    lines = subprocess.check_output(["./cells", "751", "775"], text=True).splitlines()
    rows = [tuple(map(int, line.split())) for line in lines]
    assert [q for q, _ in rows] == list(range(0, 52, 3))
    assert tuple(u for _, u in rows) == CAPS == pair_caps
    print("Verified all 18 root and pair avoidance caps.")
