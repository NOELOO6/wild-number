"""Exact rational selection across all 52 deletions of a K52 edge coloring."""
from collections import Counter
from fractions import Fraction
from math import comb


def cycle_parts(half=26):
    """All unmarked half-lengths at least two, including repeated parts."""
    def partitions(left, first):
        if not left:
            yield ()
        for part in range(first, left + 1):
            for rest in partitions(left - part, part):
                yield (part, *rest)
    return tuple(partitions(half, 2))


def root_histogram(parts):
    """The number of roots on parts of each half-length."""
    return {j: 2*j*n for j, n in Counter(parts).items()}


def centered_envelope(box_prices, half=26):
    """Upper bound on the mean signed deficit even if a box depends on the root.

    Each positive scale is applicable only for proving that some deficit is
    strictly negative. A scaled negative value need not bound its unscaled value.
    A box maps every (unmarked tuple,marked length) to its own signed charge.
    Shared color-pair budget is normalized to one.
    """
    if not box_prices or any(scale <= 0 for scale, _ in box_prices):
        raise ValueError('every selected root box needs a positive scale')
    rows = {}
    for parts in cycle_parts(half):
        freq = root_histogram(parts)
        value = sum(n*max(scale*box[parts, j] for scale,box in box_prices)
                    for j,n in freq.items())
        rows[parts] = Fraction(value, 2*half)
    return max(rows.values()), rows


def compatible_six_totals(square_at_root, ordinary_excess, ordinary_cycles,
                          global_excess, global_cycles, total_squares):
    """Necessary constraints for a local deletion and a specified global spectrum."""
    repeated = global_excess-ordinary_excess
    marked = global_cycles-ordinary_cycles
    return (0 <= square_at_root <= total_squares
            and 0 <= ordinary_excess <= ordinary_cycles
            and 2*ordinary_cycles <= 5*ordinary_excess
            and 0 <= repeated <= marked
            and 2*marked <= 5*repeated
            and square_at_root + marked <= 1275
            and 2*total_squares + 3*global_cycles <= 26*1275)


def tilted_price(root_square, root_six, squares, sixes, weights):
    """Zero-mean square and six potentials, in integer fifty-seconds."""
    a,b = weights
    return a*(52*root_square-4*squares)+b*(52*root_six-6*sixes)


def simultaneous_upper_bound(box_prices, counts, half=26):
    """Tighter mean bound from a supplied histogram of root boxes.

    For each pair an integral transportation optimum couples the root lengths
    with the known root-box counts. Supply feasible dual row prices instead
    of solving the transportation problem numerically.
    Each (scale,box,offset) has one offset per unmarked spectrum, common to all
    its root lengths, and `counts` gives the number of roots in each box.
    """
    total=2*half
    if len(box_prices)!=len(counts) or any(c<0 for c in counts) or sum(counts)!=total:
        raise ValueError('invalid root-box counts')
    if any(scale<=0 for scale,_,_ in box_prices):
        raise ValueError('nonpositive failure multiplier')
    rows={}
    for parts in cycle_parts(half):
        fixed=sum(n*offset[parts] for n,(_,_,offset) in zip(counts,box_prices))
        varying=sum(freq*max(scale*box[parts,j]-offset[parts]
                    for scale,box,offset in box_prices) for j,freq in root_histogram(parts).items())
        rows[parts]=Fraction(fixed+varying,total)
    return max(rows.values()),rows


def two_box_offsets(first, second, first_count, half=26):
    """Optimal exact offsets with two boxes and a fixed number of first-box roots."""
    if not 0<=first_count<=2*half:
        raise ValueError('invalid root count')
    off1={}
    for parts in cycle_parts(half):
        gains=sorted((first[0]*first[1][parts,j]-second[0]*second[1][parts,j],n)
                     for j,n in root_histogram(parts).items())
        remaining=2*half-first_count
        for gain,n in gains:
            if n>=remaining:
                break
            remaining-=n
        off1[parts]=gain
    return off1,{parts:0 for parts in off1}


def identify_types(source, target):
    """Give each row of the standard transfer bank its own output key.

    The returned keys map (integer id, ordinary sixes) to (unmarked spectrum,
    root length). The interface of the existing C++ kernel stays unchanged.
    """
    catalog=cycle_parts()
    rooted=sorted((j,*[x for i,x in enumerate(p) if i!=p.index(j)])
                  for p in catalog for j in set(p))
    lookup={}
    with source.open() as src, target.open('w') as dst:
        count=int(next(src))
        if count!=len(rooted):
            raise ValueError('wrong number of root types')
        print(count,file=dst)
        for index,word in enumerate(rooted):
            encoded,next_sixes,rest=next(src).split(' ',2)
            if int(encoded)%2!=(word[0]==2) or int(next_sixes)!=word[1:].count(3):
                raise ValueError('transfer bank has different root-type order')
            print(index,next_sixes,rest,file=dst,end='')
            lookup[index,int(next_sixes)]=(tuple(sorted(word)),word[0])
        if src.read().strip():
            raise ValueError('unexpected trailing data in transfer bank')
    return lookup


def compositions(total, slots):
    if slots==1:
        yield (total,)
    else:
        for x in range(total+1):
            for tail in compositions(total-x,slots-1):
                yield (x,*tail)


def decorated_spectra():
    """All multiplicity histograms on the short cycles of an unmarked pair."""
    for parts in cycle_parts():
        for rich in range(parts.count(2)+1):
            for sixes in compositions(parts.count(3),4):
                yield parts,rich,sixes


def marked_statistics(parts,rich,sixes):
    """Root frequency and (e,q,D,C), in exact units of 1/30 per color pair.

    A square has four-set multiplicity two or three; six-set multiplicities
    run from two through five. Long cycles carry no support label.
    """
    squares=parts.count(2)
    if not 0<=rich<=squares or len(sixes)!=4 or min(sixes)<0 or sum(sixes)!=parts.count(3):
        raise ValueError('inconsistent short-cycle decorations')
    D=sum(n*(60//t) for t,n in enumerate(sixes,2));C=30*sum(sixes)
    for t,n in [(2,squares-rich),(3,rich)]:
        if n:yield 2,t,4*n,(60//t,30,D,C)
    for t,n in enumerate(sixes,2):
        if n:yield 3,t,6*n,(0,0,D-60//t,C-30)
    for j,n in root_histogram(parts).items():
        if j>3:yield j,0,n,(0,0,D,C)


def spectral_upper_bound(rows,global_ranges,slopes):
    """Bound the normalized total over all color pairs by outward endpoints.

    rows map (unmarked parts, rich square count, six-decoration tuple) to a
    signed mean cost. Ranges use totals over all supports, in ordinary units,
    for square count, four-set excess, six-cycle count and six-set excess.
    """
    if len(slopes)!=4 or len(global_ranges)!=4:
        raise ValueError('four global statistics required')
    endpoint=sum(a*(hi if a>=0 else lo) for a,(lo,hi) in zip(slopes,global_ranges))
    top=None
    for (parts,rich,sixes),cost in rows.items():
        s=parts.count(2)
        stats=(s,Fraction(3*s-rich,3),parts.count(3),
               sum(Fraction(2*n,t) for t,n in enumerate(sixes,2)))
        value=cost-sum(a*z for a,z in zip(slopes,stats))
        if top is None or top<value:
            top=value
    if top is None:raise ValueError('empty spectrum')
    return top+Fraction(endpoint,1275)
