from fractions import Fraction
from pathlib import Path
import os
import subprocess
import tempfile

from cut_transfer import rooted
from socket_pair_moment import directed

here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as temp:
    runner=Path(temp)/"small"
    subprocess.run([os.environ.get("CXX","c++"),"-O2","-std=c++20",str(here/"check_socket_pair_moment.cpp"),
                    "-o",str(runner)],check=True)
    for half in [5,8]:
        for parts in rooted(half):
            data=subprocess.check_output([str(runner),*map(str,parts)],text=True)
            direct={}
            for line in data.splitlines():
                *signature,count=map(int,line.split())
                direct[tuple(signature)]=count
            exact=directed(parts)
            if direct!=exact:
                for k in sorted(direct.keys()|exact.keys()):
                    if direct.get(k,0)!=exact.get(k,0):
                        raise AssertionError((parts,k,direct.get(k,0),exact.get(k,0)))
        print(f"All directed shore signatures agree at K{2*half-1}.")
