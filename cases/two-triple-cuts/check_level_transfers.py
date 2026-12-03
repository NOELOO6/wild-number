"""Verify small directed and joint counts and the exact fixed K51 price."""
from fractions import Fraction
from math import lcm
from cut_transfer import rooted
from distinct_transfers import price
from four_cells import pointwise
from joint_transfers import joint_table
from layer_cake import distributions, layer_table
from socket_transfers import directed_table

# Upper avoidance probabilities for 751..775 using four-cell forest estimates.
CAPS = (100000000, 100000000, 100000000, 100000000, 100000000, 100000000,
        100000000, 100000000, 100000000, 97274552, 90602501, 85564649, 81616964,
        77958231, 65463072, 53918116, 43701575, 34068786)
THRESHOLDS = (372,462,534,588,624,642)


def small_cases():
    for p in (5,8):
        js=set(range(1,(2*p-1)//6+1))
        for parts in rooted(p):
            tables=distributions(parts,(),js,js)
            raw=directed_table(parts)
            fine,left,right=pointwise(parts)
            coupled=layer_table(parts)
            marked=joint_table(parts)
            for j in js:
                for s in js:
                    total=sum(cost*count for (a,b,_),hist in tables.items()
                              if (a,b)==(j,s) for cost,count in hist.items())
                    assert left[j,s]==raw[j][s]==total
                    assert right[j,s]==raw[s][j]
                    assert fine[j,s]<=coupled[j][s]<=marked[j][s]<=min(raw[j][s],raw[s][j])
        print('Every rooted type on',2*p-1,'ordinary points passed.')


def full_price(caps,thresholds):
    weights=[lcm(*thresholds)//t for t in thresholds]

    def bill(table):
        return sum(w*sum(table[j][2:]) for j,w in zip(range(3,9),weights))
    # Each coarse price is an upper bound for that same type's refined price.
    coarse=[]
    for parts in rooted(26):
        raw=directed_table(parts,caps)
        tab=[[min(raw[j][s],raw[s][j]) for s in range(9)] for j in range(9)]
        coarse.append((bill(tab),parts))
    assert len(coarse)==1575
    maxima=[]
    for square in (True,False):
        peak=-1
        checked=0
        for upper,parts in sorted(coarse,reverse=True):
            if (parts[0]==2)!=square:continue
            if upper<=peak:break
            tab=layer_table(parts,caps,js=range(3,9),ss=range(2,9))
            current=bill(tab)
            assert current<=upper
            if current>peak:peak=current;winner=(parts,tab)
            checked+=1
        maxima.append(winner)
        print('Square root',square,'refined',checked,'types, maximizer',winner[0])
    return maxima


if __name__=='__main__':
    small_cases()
    upper=price(full_price(CAPS,THRESHOLDS),751,775,CAPS,THRESHOLDS)
    assert upper==Fraction(1755497428510091855972754126350296904662204091,
                           12112120868526325285839190950098867728000000000)
    print('Upper spoil-transfer price at 751..775:',upper)
