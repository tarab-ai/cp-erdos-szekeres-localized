"""Test of the level-form conjecture of note 345 for split polygons, beyond 6 vertices.
K = max Hs, d(v) = K - Hs(v), aE(v) = longest red path ending at v.
Level form: for l = 1..K, L_l = sum_v C(d(v), l - aE(v)) <= C(K-1, l-1).
(Summing against lam^(l-1)(1-lam)^(K-l) gives sum_v lam^(aE-1)(1-lam)^(Hs-aE) <= 1.)
Score = max over the interior levels 2 <= l <= K-1 of L_l / C(K-1, l-1) (levels 1 and K always give 1 or less,
and level 1 always gives exactly 1); a counterexample has score > 1. All levels are also checked.
Usage: levelform.py random N_lo N_hi count | levelform.py search n restarts steps seed"""
import itertools, random, sys
from math import comb
from fractions import Fraction as F
from gons import stats
def score(n,col,extraK=0):
    Hs,aE=stats(n,col); K=max(Hs)+extraK; best=F(0); arg=None
    for l in range(1,K+1):
        L=sum(comb(K-h,l-a) for h,a in zip(Hs,aE) if 0<=l-a<=K-h)
        r=F(L,comb(K-1,l-1))
        if r>1: return r,l,Hs,aE
        if 1<l<K and r>best: best,arg=r,l
    return best,arg,Hs,aE
mode=sys.argv[1] if __name__=='__main__' and len(sys.argv)>1 else None
if mode=='random':
    lo,hi,cnt=map(int,sys.argv[2:5]); random.seed(1)
    for n in range(lo,hi+1):
        T=list(itertools.combinations(range(n),3)); worst=F(0); eq=0
        for _ in range(cnt):
            p=random.random(); col={t:int(random.random()<p) for t in T}
            for e in (0,1,2):
                s,_,_,_=score(n,col,e)
                if s>1: print("COUNTEREXAMPLE",n,e,col); sys.exit(1)
                if e==0: worst=max(worst,s); eq+=(s==1)
        print(f"random n={n}: {cnt} colourings (K = max Hs, +1, +2), max score {float(worst):.4f}, score 1 in {eq}")
elif mode=='search':
    n,restarts,steps,seed=map(int,sys.argv[2:6]); random.seed(seed)
    T=list(itertools.combinations(range(n),3)); best_overall=F(0)
    for r in range(restarts):
        start=random.choice(['random','red','blue','alt'])
        if start=='random': col={t:random.randint(0,1) for t in T}
        elif start=='red': col={t:1 for t in T}
        elif start=='blue': col={t:0 for t in T}
        else: col={t:(t[1]-t[0]+t[2])%2 for t in T}
        # secondary score: sum over l of ratios, to give the search a gradient
        def full(c):
            Hs,aE=stats(n,c); K=max(Hs); rs=[]
            for l in range(1,K+1):
                L=sum(comb(K-h,l-a) for h,a in zip(Hs,aE) if 0<=l-a<=K-h); rs.append(F(L,comb(K-1,l-1)))
            inner=rs[1:-1] or [F(0)]
            return (max(max(inner), max(rs) if max(rs)>1 else F(0)), sum(inner)/len(inner))
        cur=full(col); temp=0.05
        for it in range(steps):
            t=random.choice(T); col[t]^=1
            if random.random()<0.3:
                t2=random.choice(T); col[t2]^=1
            else: t2=None
            new=full(col)
            if new[0]>1: print("COUNTEREXAMPLE",n,col); sys.exit(1)
            d=float(new[0]-cur[0])+0.3*float(new[1]-cur[1])
            if d>=0 or random.random()<2.718**(d/temp): cur=new
            else:
                col[t]^=1
                if t2: col[t2]^=1
            temp*=0.9995
            best_overall=max(best_overall,cur[0])
    print(f"search n={n}: {restarts} restarts x {steps} steps (seed {seed}), no counterexample, best score {best_overall}")
