"""Exact two-failure charging lemma at K51. All numerical comparisons are integral."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
import json
from math import comb, lcm, prod
from pathlib import Path

from cut_transfer import first_supports, partitions, rooted
from repair_distribution import bridge_counts, connected, pairings

THRESHOLDS = (372, 462, 534, 588, 624, 642)
CAPS = (100000000, 100000000, 100000000, 100000000, 100000000, 100000000,
        100000000, 100000000, 100000000, 97274552, 90602501, 85564649, 81616964,
        77958231, 65463072, 53918116, 43701575, 34068786)


def states():
    result = Counter()
    for j in range(3, 9):
        root = j % 2
        for left, x in bridge_counts((0, root, 0, j)).items():
            for right, y in bridge_counts((0, 1-root, 0, 17-j)).items():
                result[j, 2*left-root, 2*right-(1-root)] += comb(17,j)*x*y
    return result


def three_part_mass():
    count = 0
    for a,b,c in ((3,4,10),(9,4,4)):
        choices = comb(17,a)*comb(17-a,b)//(1+(b==c))
        count += choices*connected((0,1,0,a))*connected((0,0,0,b))*connected((0,0,0,c))
    return Fraction(51*count, pairings(52))


@cache
def intersections(j,t,h,beta,mate):
    alpha = j % 2
    draw = (3*j-alpha)//2
    inside = h-(beta+mate==2)
    cross = 2*(t-h)-(beta+mate==1)
    outside = 26-2*t+h-(beta+mate==0)
    counts = Counter()
    for x in range(min(inside,draw)+1):
        for y in range(max(0,draw-x-outside),min(cross,draw-x)+1):
            i = 2*x+y+alpha*mate
            if i % 3 == 0:
                counts[i] += comb(inside,x)*comb(cross,y)*comb(outside,draw-x-y)
    return tuple(counts.items())


def max_support_pairs():
    """Maximum ordered support multiplicity by the two sizes and ordinary overlap."""
    maxima = Counter()
    for parts in rooted(26):
        counts = Counter()
        for (t,h,beta,mate), ways in first_supports(parts).items():
            s = (2*t-beta)//3
            if 3*s != 2*t-beta or not 3<=s<=8:
                continue
            for j in range(3,s+1):
                for i,value in intersections(j,t,h,beta,mate):
                    counts[j,s,i] += ways*value
        for mark,value in counts.items():
            maxima[mark] = max(maxima[mark], value)
    return maxima


def small_probability(j, tips):
    root = j % 2
    return Fraction(bridge_counts((0,root,0,j))[(tips+root)//2], pairings(3*j+root))


def bin_mass(multiplicity, j, s, i, x, u):
    cells = (i,3*j-i,3*s-i,51-3*j-3*s+i)
    count = 1275 if j==s else 2550
    base = Fraction(count*multiplicity*prod(partitions(t) for t in cells), partitions(51))
    cap = lambda q: Fraction(CAPS[q//3],10**8)
    if i:
        return base*prod(cap(t) for t in cells)
    # The two smaller components are independent on disjoint ordinary supports.
    # When j=s the unordered inner tip marks specify two orders if distinct.
    return (base*cap(cells[3])*min(cap(3*j),small_probability(j,x))
            *min(cap(3*s),small_probability(s,u))*(1+(j==s and x!=u)))


def common_count(j,s,i,x,y,u,v):
    """Guaranteed common repairs for fixed bridge-tip budgets on four shores."""
    a,b = 3*j,3*s
    cells = (i,a-i,b-i,51-a-b+i)
    candidates = cells[0]*cells[3]+cells[1]*cells[2]
    if i==0:
        v,y = min(v,a),min(y,b)
        return candidates-x*y-u*v + max(0,x+v-a)*max(0,u+y-b)
    loss = 0
    for inner,outer,order in ((x,y,(0,1,2,3)),(u,v,(0,2,1,3))):
        A,B,C,D = (cells[k] for k in order)
        # The separate bridge-bridge loss is bilinear in the allocations to
        # the two opposite cells. Its maximum occurs at rectangle corners.
        aends = (max(0,inner-B),min(A,inner))
        cends = (max(0,outer-D),min(C,outer))
        loss += max(p*(outer-q)+(inner-p)*q for p,q in product(aends,cends))
    return max(0,candidates-loss)


def bin_key(j,s,i,x,u):
    if i: return j,s,i,0,0
    if j==s: x,u=sorted((x,u))
    return j,s,0,x,u


def verify():
    cert = json.loads(Path(__file__).with_name('two-failure-prices.json').read_text())
    den = cert['denominator']
    extra = {tuple(row[:-1]):row[-1] for row in cert['single']}
    prices = {tuple(row[:-1]):row[-1] for row in cert['pairs']}
    assert all(v>=0 for v in (*extra.values(),*prices.values(),cert['single_padding']))
    scale = lcm(den,*THRESHOLDS)
    w = {j:scale//q for j,q in zip(range(3,9),THRESHOLDS)}
    h = states()
    base, paid = {}, {}
    for (j,x,y) in h:
        key = j,x,y
        ordinary = 9*j*(17-j)-x*y
        base[key] = max(0,scale-w[j]*ordinary)
        paid[key] = base[key]+(scale//den)*(cert['single_padding']+extra.get(key,0))
    assert set(extra)<=set(h)
    counts = max_support_pairs()
    checks = 0
    keys = sorted(h)
    for offset,(j,x,y) in enumerate(keys):
        for s,u,v in keys[offset:]:
            for i in range(0,3*j+1,3):
                if not counts[j,s,i]: continue
                key = bin_key(j,s,i,x,u)
                candidate = i*(51-3*j-3*s+i)+(3*j-i)*(3*s-i)
                credit = paid[j,x,y]+paid[s,u,v]+(scale//den)*prices.get(key,0)
                if 2*((w[j]+w[s])*max(0,candidate-x*y-u*v)+credit)<scale:
                    bound = common_count(j,s,i,x,y,u,v)
                    assert 2*((w[j]+w[s])*bound+credit)>=scale,(j,s,i,x,y,u,v)
                checks+=1
    premium = sum(Fraction(51*value*(paid[k]-base[k]),pairings(52)*scale)
                  for k,value in h.items())
    for (j,s,i,x,u),price in prices.items():
        assert counts[j,s,i]>0
        premium += Fraction(price,den)*bin_mass(counts[j,s,i],j,s,i,x,u)
    exceptional = three_part_mass()
    assert exceptional == Fraction(47794400428032,59077645778109959)
    premium += exceptional/2
    assert premium < Fraction(1711,1000000)
    print(len(h),'bridge states and',checks,'pair/overlap conditions checked.')
    print('One half of the three-component exceptional mass:',exceptional/2)
    print('Increment above the existing one-failure budget:',premium,float(premium))
    return premium


if __name__=='__main__':
    verify()
