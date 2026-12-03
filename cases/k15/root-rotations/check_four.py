"""Cross-check the five new instances and emit Lean certificate inputs."""
from wild3 import repertoire, test, closed
from itertools import combinations
import json
from pathlib import Path
def main():
    reps = dict(enumerate(repertoire(),8))
    data = json.loads(Path(__file__).with_name("four-vertices.json").read_text())
    assert [r["profile"] for r in data] == list(reps)
    print("import FourVertices\nnamespace RootRotation")
    for row in data:
        p, groups = row["profile"], row["layout"]
        assert groups == reps[p] and test(row, groups)[0] == 0
        assert row["colors"][0] == [[i,i+1] for i in range(1,15,2)]
        a,b,c,d = row["repair"]
        assert len({a,b,c,d}) == 4
        perm = {a:b, b:a, c:d, d:c}
        masks = [sum(1<<perm.get(x,x) for x in g) for g in groups]
        assert not closed(row).intersection(masks + list(map(sum,combinations(masks,2))))
        cs = [[(1<<x)+(1<<y) for x,y in pairs] for pairs in row["colors"]]
        print(f"def rows{p} : List Edges := {cs}\ndef blocks{p} : Layout := {groups}")
        print(f"theorem obstruction{p} : obstruction rows{p} blocks{p} {a} {b} {c} {d} = true := by native_decide")
    print("end RootRotation")
if __name__=="__main__":
    main()
