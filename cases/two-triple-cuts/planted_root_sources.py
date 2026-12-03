"""Certify the single planted rooted triple reduction uniformly for K51."""
import argparse
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path

SCALE = 10**8
SIZES = range(24,49,3)


def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0


def rebuild_tables(repo,directory):
    executable=directory/'avoidance'
    code=repo/'cases/absorption/avoidance.cpp'
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-fsanitize=undefined',
                    '-fno-sanitize-recover=all',str(code),'-o',str(executable)],check=True)
    for q in SIZES:
        with (directory/f'root-{q}.txt').open('w') as out:
            subprocess.run([str(executable),'51','1',str(q),'--incidence'],stdout=out,check=True)


def load_tables(directory):
    tables={}
    for q in SIZES:
        lines=[tuple(map(int,row.split())) for row in (directory/f'root-{q}.txt').read_text().splitlines()]
        assert all(index==k for k,(index,_,_) in enumerate(lines))
        tables[q]=[(lo,hi) for _,lo,hi in lines]
    return tables


def closed_supports(ordinary,root,h,mate,number,needs_root,contains):
    """Count matching-closed sets with the specified status of the planted triple."""
    if (number+needs_root)%2 or needs_root>root:return 0
    free=(ordinary+root)//2-(3-h)-(root-mate)
    if contains:
        if needs_root<mate:return 0
        add=(number+needs_root)//2-(3-h)-(needs_root-mate)
    else:
        if needs_root and mate:return 0
        add=(number+needs_root)//2-needs_root
    return choose(free,add)


def raw_sixes(q):
    """Convex upper sum of C(k_c,3) given the internal edges of 51 matchings."""
    lo, hi = q-26, q//2
    full, rem = divmod(comb(q,2)-51*lo, hi-lo)
    return ((50-full)*comb(lo,3) + full*comb(hi,3) + comb(lo+rem,3))


def clean_edges(q, root_triples):
    # Every internally matched planted candidate poisons its own subdivision.
    incidences = root_triples * max(0, 51-3*(52-q))
    return 10*raw_sixes(q) - (incidences+1)//2


def block_rate(q, count):
    rate = Fraction(1)
    for _ in range(count):
        rate *= Fraction(q//3, comb(q,3))
        q -= 3
    return rate


def separated_pairs(number, counts, ranges):
    rate = Fraction(1)
    for step in range(number):
        q = 48-6*step
        rate *= clean_edges(q,counts[q])*block_rate(q,2)/(step+1)
    return rate*ranges[48-6*number][1]


def verify(repo,tables):
    case=repo/'cases/two-triple-cuts'
    sys.path[:0]=[str(case/'forest'),str(case),str(repo/'cases/absorption'),
                  str(repo/'cases/one-extra/piece-moments')]
    from component_profiles import grouped
    from small_components import labeled_interval
    from cut_transfer import partitions
    from repair_distribution import connected,pairings

    @cache
    def planted_connected(ordinary,root,h,mate):
        # Subtract according to the proper component containing the planted triple.
        count=partitions(ordinary-3)
        for size in range(3,ordinary,3):
            for r in range(root+1):
                ways=closed_supports(ordinary,root,h,mate,size,r,True)
                if ways:
                    count-=ways*planted_connected(size,r,h,mate)*partitions(ordinary-size)
        assert 0<=count<=partitions(ordinary-3)
        return count

    def direct(h,mate):
        events={}
        for j in range(3,9):
            n=3*j
            r=j%2
            for contains in (0,1):
                ways=closed_supports(51,1,h,mate,n,r,contains)
                if not ways:continue
                if contains:
                    small=planted_connected(n,r,h,mate)
                    remaining=partitions(51-n)
                else:
                    small=Fraction(partitions(n)*connected((0,r,0,j)),pairings(n+r))
                    assert small.denominator==1
                    remaining=partitions(48-n)
                result=Fraction(ways*small*remaining,partitions(48))
                if result:events[j,contains]=result
        return events

    _, original=grouped(51,(0,1))
    for (zero,mate,h),events in original.items():
        assert zero==0 and direct(h,mate)==dict(events)
    print('All 48 one-triple profile positions match the independent component recursion.')
    conn=Fraction(connected((0,0,0,16)),pairings(48))
    matching_bound = (Fraction(1),0,0)
    from planted_bridge_prices import bridge_prices
    intrinsic_star, ordinary_stars, root_stars = bridge_prices()
    six_point = (Fraction(1),0,0)
    guarded = {}
    two_frames = (Fraction(1),0)
    cases_checked = 0
    minvalue=Fraction(1)
    pathwise=Fraction(1)
    pathwitness=None
    witness=None
    for f in (1,2,3):
        host=1059-f  # Inclusion-exclusion over the three points of T.
        for density in range((host+2)//3,host+1):
            cases_checked += 1
            ranges={}
            local_counts={}
            for q in SIZES:
                amin,amax=labeled_interval(51,1,q)
                if q==48:
                    lo,hi=density,density
                else:
                    lo=max(0,(amin+2)//3,amin-host+density,density-sum(3*(r-1)//2 for r in range(q+1,49)))
                    hi=min(comb(q,3),amax,density-(max(0,host-amax)+2)//3)
                local_counts[q]=lo
                rows=[(a,b) for a,b in tables[q][lo:hi+1] if a<=b]
                ranges[q]=Fraction(min(a for a,b in rows),SCALE),Fraction(max(b for a,b in rows),SCALE)
            exterior=sum(Fraction(comb(16,j)*connected((0,0,0,j))*pairings(48-3*j),pairings(48))
                         *ranges[48-3*j][1] for j in (2,4,6))
            exterior+=Fraction(comb(16,8)*connected((0,0,0,8))**2,2*pairings(48))
            three_pairs = separated_pairs(3,local_counts,ranges)
            weights={(0,0,0):45+f,(0,1,0):3-f,(0,0,1):3-f}
            long=sum(mult*sum(rate*ranges[48-3*j+3*contains][1]
                     for (j,contains),rate in original[key].items()) for key,mult in weights.items())
            mixed=Fraction(114-22*f,comb(47,2))*ranges[45][1]
            lower=ranges[48][0]-mixed-f*min(1-conn,exterior)-long
            if lower<minvalue:
                minvalue,witness=lower,(density,f)
            # The 48 exterior points contain at most this many labeled six-sets.
            labels=3*comb(24,3)+48*comb(22,3)
            oriented=20*labels
            degree=lambda q: min(comb(q-3,3), min(45,q-3)+3*((q-4)//2))
            p3=Fraction(16*15*14,comb(48,3)*comb(45,3)*comb(42,3))
            p4=p3*Fraction(13,comb(39,3))
            triangle=Fraction(oriented*degree(45),6)*p3*ranges[39][1]
            # A four-vertex path has two orientations and a claw six leaf orders.
            larger=Fraction(2*oriented*degree(45)*degree(42),3)*p4*ranges[36][1]
            val=lower-triangle-larger
            # Growing an ordered wedge from a high edge omits its internal
            # color: the required partner of its center lies in the first leaf.
            edgecap = clean_edges(48,local_counts[48])
            lowcap = min(edgecap,4*labels)
            # Every rejected layout has at least two nonintrinsic small
            # components, unless it is already excluded by an intrinsic color.
            # Count the exterior pairs here with all their color labels.
            pair_mass = edgecap * block_rate(48,2) * ranges[42][1]
            one_extra = ranges[48][0] - f*min(1-conn,exterior) - (pair_mass+mixed+long)/2
            six_point = min(six_point, (one_extra,density,f))
            stars = f*intrinsic_star + (45+f)*ordinary_stars + (3-f)*root_stars
            guarded[f] = min(guarded.get(f,(Fraction(1),0)), (one_extra-stars/4,density))
            if f == 1:
                two_frames = min(two_frames, (one_extra-stars/2,density))
            wedge_budget = 82*edgecap + 20*lowcap
            wedge_price = wedge_budget*block_rate(48,3)*ranges[39][1]
            matching_bound=min(matching_bound,(lower-three_pairs-wedge_price,density,f))
            if val<pathwise:pathwise,pathwitness=val,(density,f)
    assert (minvalue,witness)==(Fraction(1147891341480232377383,12497759808709175000000),(978,1))
    assert (pathwise,pathwitness)==(Fraction(31567362638737461976981,512408152157076175000000),(904,1))
    assert matching_bound==(Fraction(396983314766967071384653,105787489477589920000000000),904,1)
    assert matching_bound[0]>Fraction(3752,1000000)
    print('Exact exterior host density and multiplicity cases:',cases_checked)
    print('Only exterior pair components:',witness,minvalue,float(minvalue))
    print('Isolated edges and two-edge paths:',pathwitness,pathwise,float(pathwise))
    print('At most two edges, mutually disjoint:',matching_bound,float(matching_bound[0]))
    assert six_point == (Fraction(18619005754647214842547,512408152157076175000000),816,3)
    assert guarded == {
        1: (Fraction(194280647438847837978779,8198530434513218800000000),818),
        2: (Fraction(1148953149102020221822549,94283099996902016200000000),817),
        3: (Fraction(723487261879149579871,1071398863601159275000000),816),
    }
    assert two_frames == (Fraction(16392048091303773978779,8198530434513218800000000),818)
    print('At most one additional failed color:', six_point)
    print('Six-point completion with bounded losses for each connected color:', guarded)
    print('Two choices of exterior triple at multiplicity one:', two_frames)
    return matching_bound[0]


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[2])
    cli.add_argument('--tables',type=Path,help='Read existing root-N.txt instead of rebuilding them')
    args=cli.parse_args()
    if args.tables:
        verify(args.repo.resolve(),load_tables(args.tables))
    else:
        with tempfile.TemporaryDirectory() as temp:
            rebuild_tables(args.repo.resolve(),Path(temp))
            verify(args.repo.resolve(),load_tables(Path(temp)))
