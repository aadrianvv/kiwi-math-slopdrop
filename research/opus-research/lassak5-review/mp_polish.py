#!/usr/bin/env python3
"""At w near pi/2 the double precision run of indep_geom.py shows residuals up to 1e-2 in 'congruence' (crossing points of
nearly coincident chords are ill conditioned).  Here such polygons are polished by Newton in 50-digit arithmetic from
their vertices and Lemmas 1,2,4 and the perimeter formula are re-tested.   usage: mp_polish.py n w seed count"""
import sys; n_,w_,sd,cnt_=sys.argv[1:5]; climb_after=len(sys.argv)>5   # 5th argument: ascend the perimeter first
src=open(__file__.replace("mp_polish","indep_geom")).read(); sys.argv=["x",n_,w_,sd,"0","0"]
exec(src[:src.index("best=[];cnt=0")])
import mpmath as mp; mp.mp.dps=50
dot=lambda a,b:sum(x*y for x,y in zip(a,b)); cr=lambda a,b:[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
un=lambda a:[x/mp.sqrt(dot(a,a)) for x in a]; di=lambda a,b:mp.atan2(mp.sqrt(dot(cr(a,b),cr(a,b))),dot(a,b))
om=mp.mpf(w_); sc=mp.mpf(scale)
def ver(q): return [un([q[2*i]*sc,q[2*i+1]*sc,mp.mpf(1)]) for i in range(n)]
def res(q):
    v=ver(q); return [mp.asin(dot(un(cr(v[(i+h1)%n],v[(i+h2)%n])),v[i]))-om for i in range(n)]
def polish(q):
    q=[mp.mpf(float(x)) for x in q]
    for _ in range(8):
        r=res(q); 
        if max(map(abs,r))<mp.mpf(10)**-42: break
        J=mp.matrix(n,2*n); h=mp.mpf(10)**-22
        for k in range(2*n):
            p=list(q);p[k]+=h; d=res(p)
            for i in range(n): J[i,k]=(d[i]-r[i])/h
        y=mp.lu_solve(J*J.T,mp.matrix(r)); s=J.T*y; q=[a-s[k] for k,a in enumerate(q)]
    return q,max(map(abs,res(q)))
sS=lambda p:p-mp.mpf(4)/3*mp.acos(mp.sqrt(mp.cos(p)))
out={}
def R(k,x): out[k]=max(out.get(k,-mp.inf),x)
q=project(regular())
CL=climb_after
for m in range(cnt_:=int(cnt_)):
    q=walk(q,8,rng.choice([.05,.2,.6])); Q,rs=polish(climb(q) if CL else q); R("residual",rs); v=ver(Q); t=[];M=[]
    for i in range(n):
        N=un(cr(v[(i+h1)%n],v[(i+h2)%n])); d=dot(N,v[i]); t.append(un([a-d*b for a,b in zip(v[i],N)])); M.append(un(cr(v[i],t[i])))
    ph=[];FF=[];c=[]
    for i in range(n):
        k=(i+h2)%n; o=un(cr(M[i],M[k])); o=o if dot(o,v[i])>0 else [-a for a in o]
        A=un(cr(o,v[i]));B=un(cr(o,t[k])); ph.append(di(A,B)); c.append(di(o,v[i])); FF.append(di(v[i],t[k])); R("congruence",abs(c[-1]-di(o,v[k])))
    L=sum(di(v[i],v[(i+1)%n]) for i in range(n)); R("perim-2sumF",abs(L-2*sum(FF))); R("L/L3-1",L/mp.mpf(L3)-1); R("phi-pi/3",max(ph)-mp.pi/3); R("-E",mp.pi-sum(ph))
    R("s-s0x",max(ci-om/2-mp.asin(mp.mpf(1)/3)/2*3*mp.tan(p/2)**2 for ci,p in zip(c,ph)))
    R("Lemma2",max(f/mp.mpf(L3)*2*mp.pi-(p-sS(p)) for f,p in zip(FF,ph))); R("E/SumS",(sum(ph)-mp.pi)/sum(map(sS,ph)))
print(f"n={n} w={w_} polygons {cnt_}:",{k:mp.nstr(x,4) for k,x in out.items()})
