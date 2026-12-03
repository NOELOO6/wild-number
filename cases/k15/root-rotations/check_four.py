"""Cross-check the five new instances and emit Lean certificate inputs."""
from wild3 import repertoire, test, closed
from itertools import combinations, product
import json
from pathlib import Path
def check_no_star(row):
    outside = list(range(3,15))
    bad = closed(row)
    total = 0
    for targets in product(*([i]+outside for i in range(3))):
        if len(set(targets)) != 3:
            continue
        total += 1
        exchange = {}
        for i,j in enumerate(targets):
            exchange[i],exchange[j] = j,i
        ms = [sum(1<<exchange.get(x,x) for x in group) for group in row["layout"]]
        assert bad.intersection(ms + list(map(sum, combinations(ms,2))))
    assert total == 1753

def main(star=False):
    reps = dict(enumerate(repertoire(),8))
    data = json.loads(Path(__file__).with_name("no-star.json" if star else "four-vertices.json").read_text())
    assert [r["profile"] for r in data] == list(reps)
    print("import Star" if star else "import FourVertices")
    print("namespace RootRotation")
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
        if star:
            check_no_star(row)
            print(f"theorem restricted{p} : noStar rows{p} blocks{p} = true := by native_decide")
    print("end RootRotation")
if __name__=="__main__":
    import sys
    main("--star" in sys.argv)
