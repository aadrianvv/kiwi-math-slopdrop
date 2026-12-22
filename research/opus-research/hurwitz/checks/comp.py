# G_g(mu)*prod(mu) as polynomial in x (integer coefs after factor 2^d): recursion with x=(1+t)/(1-t)
import sys,time,itertools,pickle
from functools import lru_cache
from flint import fmpz_poly, fmpq_poly, fmpq
sys.setrecursionlimit(100000)
D=int(sys.argv[1]) if len(sys.argv)>2 else 5; GM=int(sys.argv[2]) if len(sys.argv)>2 else 1
X=fmpz_poly([0,1])
T={}  # (g,mu)-> poly  h = 2^d * prod(mu) * G
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield (k,)+p
def srt(l): return tuple(sorted(l,reverse=True))
Z=fmpz_poly([])
from math import comb
def subs(S):
    # multiset splits (I1,I2,mult)
    vals=sorted(set(S),reverse=True); cnt=[S.count(v) for v in vals]
    for c in itertools.product(*[range(k+1) for k in cnt]):
        m=1; I=[];J=[]
        for v,k,q in zip(vals,cnt,c):
            m*=comb(k,q); I+= [v]*q; J+=[v]*(k-q)
        yield tuple(I),tuple(J),m
# h normalisation: h(sigma) for fixed perm. recursion multiplied by prod mu_S: h(mu)= sum_i mu_i h(join) + sum_{a+b=m1} [h_{g-1}(a,b,S)+ sum h h]
def main():
    for g in range(GM+1):
        for d in range(1,D+1):
            ps=sorted(parts(d),key=len)
            for mu in ps:
                if d==1:
                    T[g,mu]= X if g==0 else Z; continue
                m1=mu[-1]; S=mu[:-1]; h=Z
                for i in range(len(S)):
                    if i and S[i]==S[i-1]: continue
                    h+= S[i]*S.count(S[i])*T[g,srt(S[:i]+S[i+1:]+(S[i]+m1,))]
                if m1>1:
                    sp=list(subs(S))
                    for a in range(1,m1):
                        b=m1-a
                        if a>b: continue
                        f=1 if a==b else 2
                        if g: h+= f*T[g-1,srt(S+(a,b))]
                        for I,J,m in sp:
                            u=srt(I+(a,)); v=srt(J+(b,))
                            for g1 in range(g+1):
                                h+= f*m*T[g1,u]*T[g-g1,v]
                    if d==2 and g==0: h-=1
                T[g,mu]=h
        print("genus",g,time.time()-t0,flush=True)
if __name__=="__main__":
  t0=time.time(); main()
if __name__=="__main__": pickle.dump({k:[int(c) for c in v.coeffs()] for k,v in T.items()},open(f"T_{D}_{GM}.pkl","wb"))
