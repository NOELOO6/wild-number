"""Check a witness table for all normalized lifts of Wolfe's starter."""
import sys
from itertools import combinations
from pathlib import Path

from check_wolfe52 import STARTER, translate

MASK64 = (1 << 64) - 1

def layout(mark, trial):
    vertices = [v for v in range(52) if v != mark]
    state = trial * 53 + mark
    for i in range(50, 0, -1):
        state = (state + 0x9E3779B97F4A7C15) & MASK64
        z = ((state ^ (state >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        j = (z ^ (z >> 31)) % (i + 1)
        vertices[i], vertices[j] = vertices[j], vertices[i]
    blocks = [-1]*52
    for j,v in enumerate(vertices):
        blocks[v] = j//3
    return blocks

def rank_check():
    equations = [0]*13
    for a,b in STARTER:
        d = (b-a)%25
        equations[min(d,25-d)] ^= (1 << (a%25)) ^ (1 << (b%25))
    # All XOR combinations of the 12 equations and the normalization bit.
    span = {0}
    for row in equations[1:] + [1 << 24]:
        span |= {x ^ row for x in span}
    assert len(span) == 8192
    return equations[1:]

def palette(mask):
    def switch(x):
        return (x+25)%50 if x<50 and mask & (1 << (x%25)) else x
    base = [(switch(a),switch(b)) for a,b in STARTER+[(0,50),(1,51)]]
    lengths = {min((a-b)%50,(b-a)%50) for a,b in base[:-2]}
    assert lengths == set(range(1,25))
    return [[(translate(a,k),translate(b,k)) for a,b in base] for k in range(50)] + [
        [(x,x+25) for x in range(25)] + [(50,51)]]

def connected(factor, blocks):
    adj = [0]*17
    for a,b in factor:
        u,v = blocks[a],blocks[b]
        if min(u,v) >= 0:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    reached = queue = 1
    while queue:
        lo = queue & -queue
        queue ^= lo
        fresh = adj[lo.bit_length()-1] & ~reached
        reached |= fresh
        queue |= fresh
    return reached == (1 << 17)-1

def spectrum(factors):
    mates = []
    for f in factors:
        mate = {}
        for a,b in f:
            mate[a],mate[b] = b,a
        mates.append(mate)
    ham = short = 0
    for f,g in combinations(mates,2):
        remaining = set(range(52))
        lengths = []
        while remaining:
            x = start = min(remaining)
            n = 0
            while True:
                remaining.remove(x)
                remaining.remove(f[x])
                x = g[f[x]]
                n += 2
                if x == start:
                    break
            lengths.append(n)
        ham += lengths == [52]
        short += min(lengths) < 8
    return ham,short

def main():
    rows = [tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
    eq = rank_check()
    assert len(rows) == 4096 and len({r[0] for r in rows}) == 4096
    assert all(0 <= r[0] < 1<<24 and all((r[0]&v).bit_count()%2 == 0 for v in eq) for r in rows)
    assert all(len(r)==4 and all(0 <= t <= 105 for t in r[1:]) for r in rows)
    small = '--sample' in sys.argv[2:]
    for mask,*trials in (rows[:2]+rows[-1:] if small else rows):
        factors = palette(mask)
        for mark,trial in zip((0,50,51),trials):
            blocks=layout(mark,trial)
            assert all(connected(f,blocks) for f in factors), (mask,mark)
        if mask in (0,128):
            assert spectrum(factors) == ((1275 if mask==0 else 725),0)
    print('Three sample lifts passed.' if small else 'All 12288 orbit witnesses passed independent graph traversal.')
if __name__ == '__main__':
    main()
