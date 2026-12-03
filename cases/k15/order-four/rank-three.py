from itertools import combinations, permutations
def subgroup(xs):
 a={0}
 for x in xs:a|={v^x for v in list(a)}
 return sum(1<<v for v in a)
subs=sorted({subgroup(t) for k in range(4) for t in combinations(range(1,8),k)})
autos=[]
for a,b,c in permutations(range(1,8),3):
 if a^b==c:continue
 p=[0,a,b,a^b,c,c^a,c^b,c^b^a]
 autos.append({s:sum(1<<p[i] for i in range(8) if s>>i&1) for s in subs})
def go(rem,fixed,small,choice):
 if not rem:
  if all(x in (0,2,4) for x in fixed):yield tuple(choice)
  return
 for idx in range(small,len(subs)):
  s=subs[idx];length=8//s.bit_count()
  if length>rem:continue
  f=[x+length*((s>>(i+1))&1) for i,x in enumerate(fixed)]
  if max(f)<=4:yield from go(rem-length,f,idx,choice+[s])
inputs=list(go(16,[0]*7,0,[]))
keys={min(tuple(sorted(p[h] for h in case)) for p in autos) for case in inputs}
print(len(inputs),len(keys))
for k in sorted(keys): print('-'.join(map(str,k)))
