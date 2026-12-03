from itertools import combinations,combinations_with_replacement,permutations,product
import json
cells=list(combinations_with_replacement(range(4),2))
def profile(cnt):
 return min(tuple(cnt.get(tuple(sorted((p[i],p[j]))),0) for i,j in cells) for p in permutations(range(4)))
def repertoire():
 reps=set()
 for lst in combinations_with_replacement(cells,6):
  if any(sum(e.count(i) for e in lst)!=3 for i in range(4)):continue
  v={0}
  for _ in range(3):
   for a,b in lst:
    if a in v or b in v:v.update((a,b))
  if len(v)!=4:continue
  reps.add(profile({e:lst.count(e) for e in cells}))
 for key in sorted(reps):
  bs=[[0,1,2],[],[],[],[]]
  u=3
  for (i,j),k in zip(cells,key):
   for _ in range(k):
    bs[i+1].append(u);bs[j+1].append(u+1);u+=2
  yield bs
def closed(row):
 Cs=row['colors']
 assert len(Cs)==15 and len({tuple(sorted(e)) for c in Cs for e in c})==105
 bad=set()
 for c in Cs:
  vs=[v for e in c for v in e]
  assert len(set(vs))==len(vs)==14
  z,=set(range(15)).difference(vs)
  masks=[2**a+2**b for a,b in c]
  bad.update(m+2**z for m in masks)
  bad.update(map(sum,combinations(masks,3)))
 return bad
def test(row,bs):
 bad=closed(row)
 ms=[sum(2**v for v in b) for b in bs]
 def valid(ms):return not bad.intersection(ms) and not bad.intersection(map(sum,combinations(ms,2)))
 assert bad.intersection(ms)=={7} and not bad.intersection(map(sum,combinations(ms,2)))
 for i,j in combinations(range(5),2):
  for a,b in product(bs[i],bs[j]):
   ns=ms.copy();ns[i]^=2**a+2**b;ns[j]^=2**a+2**b
   assert not valid(ns)
 wins=[]
 for i,j in permutations(range(1,5),2):
  for a,b,c in product(bs[0],bs[i],bs[j]):
   ns=ms.copy();ns[0]^=2**a+2**c;ns[i]^=2**b+2**a;ns[j]^=2**c+2**b
   if valid(ns):wins.append((a,b,c))
 return len(wins),[sum(a==v for a,b,c in wins) for v in bs[0]],wins[:1]
