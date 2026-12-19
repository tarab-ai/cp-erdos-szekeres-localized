"""Localized cups-caps test: sum_p 1/binom(c(p)+d(p)-2, c(p)-1) <= 1 ?
c(p) = longest cup through p, d(p) = longest cap through p."""
import random, sys
from fractions import Fraction
from math import comb
def through(P, sign):
    # sign=+1 cups (slopes increasing), -1 caps
    n=len(P); P=sorted(P)
    sl=lambda i,j: Fraction(P[j][1]-P[i][1], P[j][0]-P[i][0])
    end={}; st={}
    for j in range(n):
        for i in range(j):
            end[i,j]=2
            for h in range(i):
                if sign*(sl(h,i)-sl(i,j))<0: end[i,j]=max(end[i,j],end[h,i]+1)
    for i in range(n-1,-1,-1):
        for j in range(i+1,n):
            st[i,j]=2
            for k in range(j+1,n):
                if sign*(sl(i,j)-sl(j,k))<0: st[i,j]=max(st[i,j],st[j,k]+1)
    T=[1]*n
    for p in range(n):
        for i in range(p): T[p]=max(T[p],end[i,p])
        for j in range(p+1,n): T[p]=max(T[p],st[p,j])
        for i in range(p):
            for j in range(p+1,n):
                if sign*(sl(i,p)-sl(p,j))<0: T[p]=max(T[p],end[i,p]+st[p,j]-1)
    return P,T
def f(P):
    _,c=through(P,1); _,d=through(P,-1)
    return sum(Fraction(1,comb(c[i]+d[i]-2,c[i]-1)) for i in range(len(P))), c, d
if __name__=="__main__":
  random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
  worst=0
  for trial in range(4000):
      n=random.randint(3,14)
      mode=trial%3
      if mode==0: P=[(random.randint(0,10**6),random.randint(0,10**6)) for _ in range(n)]
      elif mode==1: P=[(random.randint(0,10**6),random.randint(0,40)) for _ in range(n)]
      else:
          P=[]
          for _ in range(n):
              x=random.randint(-1000,1000); P.append((x, x*x*random.choice([1,-1])//(random.randint(1,5))+random.randint(-30,30)))
      if len(set(p[0] for p in P))<n: continue
      v,c,d=f(P)
      if v>worst: worst=v; print(n,v,float(v))
      if v>1: print("VIOLATION",P,c,d); break
  print("worst",worst)
