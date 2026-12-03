"""Count both cut directions on the same fully labeled pair of tips and support profiles."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial
from conditional_swaps import refinements
from socket_transfers import still_connected


@cache
def tip_count(u,v,mark,cross,side,kind,bounds):
    du=-1 if side==0 else 1
    a,b=u+du,v-du
    if kind==2:
        return refinements(a,b,1-mark,cross,bounds),0
    h=cross+1-2*kind
    l=refinements(a,b,mark,h,bounds)
    nb=still_connected(a,b,mark,h,1-side,1-side if kind else side,bounds)
    return l,nb


@cache
def pair_count(ad,bd,typ,other,bounds):
    l,lb=tip_count(*ad,typ,bounds)
    r,rb=tip_count(*bd,other,bounds)
    return l*r-(l-lb)*(r-rb)


def socket_index(a,b,c,d):
    return ((a*2+b)*3+c)*3+d


def cycle_forms(length,rooted):
    """A free support bit per edge of each color, with root at vertex 1."""
    forms=Counter()
    for mask in range(1<<(2*length)):
        A=[(mask>>(x//2))&1 for x in range(2*length)]
        B=[(mask>>(length+(x-1)//2%length))&1 for x in range(2*length)]
        # d(2i+1)=2(i+1), d(2i)=2i-1.
        mate=lambda x: (x+(1 if x%2 else -1))%(2*length)
        alpha,beta,eta,gamma=(A[1],B[1],B[0],A[2]) if rooted else (0,0,0,0)
        profile=[0]*36
        for x,(a,b) in enumerate(zip(A,B)):
            if rooted and x==1:continue
            ck=2 if rooted and x==0 else int(B[x^1]!=b)
            dk=2 if rooted and x==2 else int(A[mate(x)]!=a)
            profile[socket_index(a,b,ck,dk)]+=1
        crossC=[sum((not rooted or k!=0) and A[2*k]==a and B[2*k]!=B[2*k+1]
                    for k in range(length)) for a in range(2)]
        crossD=[sum((not rooted or k!=0) and B[2*k+1]==b and A[2*k+1]!=A[(2*k+2)%(2*length)]
                    for k in range(length)) for b in range(2)]
        forms[alpha,beta,eta,gamma,sum(A)-alpha,sum(B)-beta,
              sum(a*b for a,b in zip(A,B))-alpha*beta, *crossC,*crossD,tuple(profile)]+=1
    return forms


SQUARES=tuple(cycle_forms(2,False).items())
assert len(SQUARES)==9


def free_squares(count,loA,hiA,loB,hiB):
    """Enumerate histograms of the nine kinds with constrained ordinary shore sizes."""
    rows=sorted(SQUARES,key=lambda z:(-z[0][5],-z[0][4]))
    dense=[[s[4:11],tuple((i,k) for i,k in enumerate(s[-1]) if k),m] for s,m in rows]
    powers=[tuple(m**i for i in range(count+1)) for _,_,m in dense]
    choose=[tuple(comb(i,j) for j in range(i+1)) for i in range(count+1)]
    hist=[0]*9
    def walk(pos,rest,a,b,mult):
        if a>hiA or b>hiB:return
        if a+4*rest<loA or b+4*rest<loB:return
        if pos==8:
            hist[8]=rest
            di,_,_=dense[pos]
            a+=rest*di[0];b+=rest*di[1]
            if not loA<=a<=hiA or not loB<=b<=hiB:return
            total=[0]*7;sockets=[0]*36
            for n,(d,profile,_) in zip(hist,dense):
                if n:
                    for k in range(7):total[k]+=n*d[k]
                    for k,v in profile:sockets[k]+=n*v
            yield (*total,tuple(sockets),mult*powers[pos][rest])
            return
        da,db=dense[pos][0][:2]
        for n in range(rest+1):
            hist[pos]=n
            yield from walk(pos+1,rest-n,a+n*da,b+n*db,mult*choose[rest][n]*powers[pos][n])
    yield from walk(0,count,0,0,1)


@cache
def components_forms(parts,rooted):
    if not parts:
        return {tuple([0]*11+[tuple([0]*36)]):1}
    if len(parts)==1:return cycle_forms(parts[0],rooted)
    root=cycle_forms(parts[0],rooted)
    tail=components_forms(parts[1:],False)
    tally=Counter()
    for x,n in root.items():
        for y,m in tail.items():
            tally[(*[a+b for a,b in zip(x[:-1],y[:-1])],
                   tuple(a+b for a,b in zip(x[-1],y[-1])))]+=n*m
    return tally


def pointwise(parts,bounds=(),js=None,ss=None):
    """Return the joint cap and the two unrestricted directed bills as checks."""
    p=sum(parts);n=2*p-1
    allowed=set(range(1,n//6+1))
    js=set(js or allowed);ss=set(ss or allowed)
    pairs=Counter();forward=Counter();reverse=Counter()
    core=[parts[0],*[k for k in parts[1:] if k!=2]]
    specials=components_forms(tuple(core),True)
    nfree=parts[1:].count(2)
    upper=2*sum(core)
    for fa,fb,fi,fc0,fc1,fd0,fd1,fp,weight in free_squares(nfree,
        3*min(js)-upper,3*max(js),3*min(ss)-upper,3*max(ss)):
        for (alpha,beta,eta,gamma,ra,rb,ri,rc0,rc1,rd0,rd1,rp),m in specials.items():
            a,b=fa+ra,fb+rb
            if a%3 or a//3 not in js or b%3 or b//3 not in ss:continue
            i=fi+ri
            if i%3==0:continue
            g=int(i%3==2) # 0 chooses x in A ∩ B, 1 chooses x in A outside B.
            cg1=(i,a-i,1-eta if alpha else -1,fc1+rc1,g)
            cg0=(b-i,n-a-b+i,1-eta if not alpha else -1,fc0+rc0,1-g)
            dg1=(i,b-i,1-gamma if beta else -1,fd1+rd1,g)
            dg0=(a-i,n-a-b+i,1-gamma if not beta else -1,fd0+rd0,1-g)
            xg=socket_index(1,1-g,0,0);yg=socket_index(0,g,0,0)
            both=old=new=0
            for cp,dp in product(range(3),repeat=2):
                x=fp[xg+3*cp+dp]+rp[xg+3*cp+dp]
                if not x:continue
                for cq,dq in product(range(3),repeat=2):
                    y=fp[yg+3*cq+dq]+rp[yg+3*cq+dq]
                    if not y:continue
                    f=pair_count(cg1,cg0,cp,cq,bounds)
                    r=pair_count(dg1,dg0,dq if g else dp,dp if g else dq,bounds)
                    w=x*y
                    old+=w*f;new+=w*r;both+=w*min(f,r)
            j,s=a//3,b//3
            pairs[j,s]+=weight*m*both
            forward[j,s]+=weight*m*old;reverse[j,s]+=weight*m*new
    return pairs,forward,reverse
