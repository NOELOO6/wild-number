from cut_transfer import transfer, rooted, changed_cuts
from collections import Counter
from itertools import combinations

def masks(points):
    if not points:
        yield ()
        return
    for y,z in combinations(points[1:],2):
        block = (1 << points[0]) | (1<<y) | (1<<z)
        for tail in masks([p for p in points if not (block >> p & 1)]):
            yield (block,) + tail

def closed(mask, color):
    return all((mask & e) in (0,e) for e in color)

def direct(parts):
    n=2*sum(parts)-1
    c=[];d=[];offset=0
    for k in parts:
        for j in range(k):
            c.append(3 << (offset+2*j))
            d.append((1 << (offset+2*j+1)) | (1 << (offset+2*((j+1)%k))))
        offset+=2*k
    points=[p for p in range(n+1) if p!=1]
    total=Counter()
    for blocks in masks(points):
        # At n=9 the unique shorter side of a disconnection is one triple.
        aa=[b for b in blocks if closed(b|2,c)]
        if not aa:continue
        for u,v in combinations(points,2):
            flip=(1<<u)|(1<<v)
            crossed=sum((a&flip) not in (0,flip) for a in aa)
            if not crossed:continue
            for b in blocks:
                if (b&flip) not in (0,flip) and closed((b^flip)|2,d):
                    total[1,1]+=crossed
    return total

for parts in [(5,),(2,3),(3,2)]:
    counts=transfer(parts)
    assert counts==direct(parts), (parts,counts,direct(parts))
    print(parts,counts)


# At K15 compare the whole table to direct subsets of the matching edges,
# independently of the cycle transfer and distinguished-edge counts.
def direct_supports(parts):
    n = 2*sum(parts)-1
    colors = [[], []]
    offset = 0
    for k in parts:
        for j in range(k):
            colors[0].append(3 << (offset+2*j))
            colors[1].append((1 << (offset+2*j+1)) | (1 << (offset+2*((j+1)%k))))
        offset += 2*k
    supports = []
    for color in colors:
        masks = []
        for l in range(1,len(color)+1):
            for picked in combinations(color,l):
                mask = sum(picked) & ~2
                a = mask.bit_count()
                if 0 < a <= n//2 and a%3 == 0:
                    masks.append((mask,a))
        supports.append(masks)
    counts = Counter()
    for x,a in supports[0]:
        for y,b in supports[1]:
            counts[a//3,b//3] += changed_cuts(n,a,b,(x&y).bit_count())
    return counts


for parts in rooted(8):
    assert direct_supports(parts) == transfer(parts)
print("Direct support enumeration agreed on all eleven rooted K15 types.")
