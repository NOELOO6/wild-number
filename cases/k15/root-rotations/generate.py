from wild3 import repertoire,test
from pathlib import Path
import json,sys,hashlib
expected={'obstructions': 'b7868ed84412ec3e77027de07152bc877df144bfbe3e7652e4587b16fc76f16b', 'rooted-additions': '3e818d3354a43f61f22f29bf6e5457a10309e78b71b647ac58ee03d498761142'}
B=dict(enumerate(repertoire(),8))
print("import Rotations\nnamespace RootRotation")
seen=set()
for name in ['obstructions','rooted-additions']:
    rows=json.loads((Path(sys.argv[1])/('one-swap-'+name+'.json')).read_text())
    assert hashlib.sha256(json.dumps(rows,sort_keys=True).encode()).hexdigest()==expected[name]
    for row in rows:
        p=row['profile']
        if p not in B: continue
        seen.add(p)
        n,counts,_=test(row,B[p])
        cols=[[2**a+2**b for a,b in edges] for edges in row['colors']]
        print(f'''def cols{p} : List Edges := {cols}
def layout{p} : Layout := {B[p]}
theorem check{p} : noSwap cols{p} layout{p} = true ∧
    counts cols{p} layout{p} = {counts} := by native_decide
''')
assert seen==set(range(8,13))
print("end RootRotation")
