"""Enumerate the complete CLOSED square lattice-count spectrum. No floating comparisons."""
from functools import cmp_to_key
from math import isqrt, gcd
import sys

def sign(k):
    return (k>0)-(k<0)

def qsign(a,b,D):
    if not b or not D:return sign(a)
    if not a or sign(a)==sign(b):return sign(b)
    return sign(a)*sign(a*a-b*b*D)

def compare_sin(P,Q):
    # Compare (c+d√D)/h and (e+f√E)/k.
    _,_,c,d,D,h=P
    _,_,e,f,E,k=Q
    a,b,g=c*k-e*h,d*k,-f*h
    if D==E:return qsign(a,b+g,D)
    x,y=qsign(a,b,D),sign(g) if E else 0
    if not y:return x
    if not x or x==y:return y
    return x*qsign(a*a+b*b*D-g*g*E,2*a*b,D)

def orient(C,S,den,D):
    r=isqrt(D)
    if r*r==D:
        C=(C[0]+r*C[1],0)
        S=(S[0]+r*S[1],0)
        D=0
    g=gcd(den,gcd(gcd(*C),gcd(*S)))
    return (C[0]//g,C[1]//g,S[0]//g,S[1]//g,D,den//g)

def event(a,b,d):
    h=a*a+b*b
    D=h-d*d
    if h==0 or D<0:return
    for eps in [-1,1]:
        C=(a*d,-b*eps)
        S=(b*d,a*eps)
        if qsign(*S,D)>=0 and qsign(C[0]-S[0],C[1]-S[1],D)>=0:
            yield orient(C,S,h,D)

def rotations(n,B):
    values={(1,0,0,0,0,1),(0,1,0,1,2,2)}
    for a in range(-2*B,2*B+1):
        for b in range(-2*B,2*B+1):
            for d in (0,n,-n):values.update(event(a,b,d))
    for a in range(-B,B+1):
        for b in range(-B,B+1):
            for d in (4+n,4-n,-4+n,-4-n):values.update(event(2*a,2*b,d))
    old=None
    for P in sorted(values,key=cmp_to_key(compare_sin)):
        if old is not None:
            if compare_sin(old,P)==0:continue
            u,v,h=0,1,2
            while True:
                u,v,h=2*u,2*v,2*h
                w=(u+v)//2
                orient_mid=(h*h-w*w,0,2*h*w,0,0,h*h+w*w)
                if compare_sin(orient_mid,old)<=0:u=w
                elif compare_sin(orient_mid,P)>=0:v=w
                else:
                    yield orient_mid
                    break
        yield P
        old=P

def grid_at(n,B,R):
    a,b,c,d,D,h=R
    lo,hi=(-4*h,0),(4*h,0)
    def cmp(p,q):return qsign(p[0]-q[0],p[1]-q[1],D)
    ev_u,ev_v={lo,hi},{lo,hi}
    rect=[]
    for x in range(-B,B+1):
        for y in range(-B,B+1):
            u,v=2*(a*x+c*y),2*(-c*x+a*y)
            ud,vd=2*(b*x+d*y),2*(-d*x+b*y)
            U0,U1=(u-n*h,ud),(u+n*h,ud)
            V0,V1=(v-n*h,vd),(v+n*h,vd)
            if cmp(U1,lo)<0 or cmp(U0,hi)>0 or cmp(V1,lo)<0 or cmp(V0,hi)>0:continue
            if cmp(U0,lo)<0:U0=lo
            if cmp(U1,hi)>0:U1=hi
            if cmp(V0,lo)<0:V0=lo
            if cmp(V1,hi)>0:V1=hi
            ev_u.update((U0,U1));ev_v.update((V0,V1))
            rect.append((U0,U1,V0,V1))
    u={p:2*i for i,p in enumerate(sorted(ev_u,key=cmp_to_key(cmp)))}
    v={p:2*i for i,p in enumerate(sorted(ev_v,key=cmp_to_key(cmp)))}
    M,K=2*len(u),2*len(v)
    arr=[[0]*K for _ in range(M)]
    for l,r,b,t in rect:
        i,j,k,m=u[l],u[r]+1,v[b],v[t]+1
        arr[i][k]+=1;arr[j][k]-=1;arr[i][m]-=1;arr[j][m]+=1
    counts, generic=set(),set()
    for i in range(M-1):
        s=0
        for j in range(K-1):
            s+=arr[i][j]
            arr[i][j]=s+(arr[i-1][j] if i else 0)
            counts.add(arr[i][j])
            if i%2 and j%2:generic.add(arr[i][j])
    return counts,generic

def spectrum(n):
    B=isqrt((n+4)**2//2)
    counts,generic=set(),set()
    rs=list(rotations(n,B))
    assert compare_sin(rs[0],(1,0,0,0,0,1))==0
    assert compare_sin(rs[-1],(0,1,0,1,2,2))==0
    assert all(compare_sin(a,b)<0 for a,b in zip(rs,rs[1:]))
    for p in rs:
        a,g=grid_at(n,B,p)
        counts.update(a)
        generic.update(g)
    assert generic==set(range(min(generic),max(generic)+1))
    return counts,generic,len(rs)
if __name__=='__main__':
    for n in range(1,(int(sys.argv[1]) if len(sys.argv)>1 else 8)+1):
        counts,generic,steps=spectrum(n)
        print(f"{n}: open strata {min(generic)}..{max(generic)}; boundary-only {sorted(counts-generic)}; {steps} orientation samples",flush=True)
