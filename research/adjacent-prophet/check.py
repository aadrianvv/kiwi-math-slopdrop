#!/usr/bin/env python3
"""Exact adjacent-horizon supersolution certificates for k=2,...,10.
Requires NumPy. Run with Python assertions enabled.
"""
import numpy as np

def chk(k,mul,lin, N=4096,M=64,B=4,S=1<<23):
    ids=np.arange(2*B*M+1,dtype=np.int64)
    R=2*B*M
    # score slope penalty g(u) = u^2/mul -lin*u/128 + k*lin/128-k*(k+1)/mul.
    C=((k*(k+1)*S*S+mul-1)//mul - k*lin*(S*S//128))
    def node(V,i):
        assert V.min()>=-32*S and V.max()<=32*S
        f=N-2*i
        tmp=np.diff(V,axis=1)*M
        assert tmp.min()>=0 and tmp.max()<=S
        slopes=np.column_stack((np.zeros(k,dtype=np.int64),tmp,np.full(k,S,dtype=np.int64)))
        d=np.maximum(f*slopes[:,:-1],f*slopes[:,1:])+N*(lin*(S//128)-V)
        a=np.maximum(0,ids*N-f*M)
        b,r=np.divmod(a,N)
        d[1:]+=(N-r)*V[:-1,np.minimum(b,R)]+r*V[:-1,np.minimum(b+1,R)] + (S//M)*np.maximum(0,a-N*R)
        d=(d+N-1)//N
        assert np.max(d)<=28*S
        # maximum positive departure above chord on equal-length translated cells
        gap=max(0,int((-np.diff(slopes,axis=1)).max()))
        return d,(gap+4*M-1)//(4*M)
    def H(d):return C+(mul*np.maximum(0,d)**2+3)//4
    V=(ids-B*M)[None,:]*(S//M)-S*np.arange(1,k+1,dtype=np.int64)[:,None]
    d,gap=node(V,0)
    correction=0
    assert k<=10 and mul<=19 and lin<=90 and N in (4096,8192)
    for i in range(N):
        W=V+(H(d)+N*S-1)//(N*S)
        W=np.maximum.accumulate(W,axis=1)
        grid=ids*(S//M)
        W=grid+np.minimum.accumulate(W-grid,axis=1)
        e,hgap=node(W,i+1)
        eps=max(gap,hgap)+(2*S+N-1)//N
        assert eps<=S
        correction+=max(0,int((H(np.maximum(d,e)+eps)-N*S*(W-V)).max()))
        V,d,gap=W,e,hgap
    num=int(V[-1,B*M])*N*S+correction
    den=N*S*S
    print('k =', k, ' start bound =', num, '/', den, flush=True)
    assert 50*num < -den


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run with assertions enabled")
    for k, mul, lin in [(2,8,32), (3,10,45), (4,12,52),
                        (5,14,56), (6,15,64), (7,16,70),
                        (8,17,79), (9,18,84), (10,19,90)]:
        chk(k, mul, lin, N=4096 if k<=7 else 8192)
    print("All start bounds below -1/50.")

