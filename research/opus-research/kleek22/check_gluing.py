#!/usr/bin/env python3
"""Floating point illustration of the gluing step of PROOF.md (N = 9, dimension 6).

Takes charts for a few 9-gons, truncates the 6-dimensional polyhedra to blocks, places affine
copies at points of the sphere, takes the convex hull P of all block vertices, and compares the
support function of the plane section of P with that of the target 9-gon (linear programs).
A test only, not a part of the proof.   usage: check_gluing.py [number of blocks] [seed]
"""
import sys, random, itertools, numpy as np
from scipy.spatial import HalfspaceIntersection
from scipy.optimize import linprog
from scipy.linalg import null_space
import check_charts as cc
F=cc.F
nb=int(sys.argv[1]) if len(sys.argv)>1 else 3; rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 5)
def small_polygon():
    while True:
        U=cc.polygon(rng)
        if min(cc.det(U[i-2],U[i-1],U[i]) for i in range(9))>F(1,3000): return U
blocks=[]
for _ in range(nb):
    U=small_polygon(); r=cc.find(U,rng); w,(b,c,d),(m1,m2),Y=r['w'],r['T'],r['m'],r['Y']
    A=np.zeros((3,9)); A[0,[w,b]]=1; A[0,[c,d]]=-1; A[1,[Y[0],Y[2]]]=1; A[1,[Y[1],Y[3]]]=-1
    h=np.zeros(9); h[[m1,m2]]=1
    for g,i in zip(r['g'],Y): h[i]=g
    for e,i in zip(r['eta'],(w,b,c,d)): h[i]+=float(r['D'])*e
    A[2]=h
    Uf=np.array([[float(x),float(y)] for x,y in U])
    M=np.vstack([A[0]*np.ones(9)*1.0,A[0]*Uf[:,0],A[0]*Uf[:,1],A[1],A[1]*Uf[:,0],A[1]*Uf[:,1],h,h*Uf[:,0],h*Uf[:,1]])
    lam=np.linalg.solve(M,np.array([0,0,0,0,0,0,1.,0,0])); assert lam.min()>0
    zm=np.zeros(9)            # nonnegative kernel vector with h<0
    zm[b]=1; zm[c if h[b]+h[c]<h[b]+h[d] else d]=1
    z0=np.ones(9)+zm*h.sum()/(-h@zm); assert abs(A@z0).max()<1e-9 and z0.min()>0
    # vertices of the target polygon
    V=[np.linalg.solve(Uf[[i,(i+1)%9]],[1,1]) for i in range(9)]; V=np.array(V)
    R=max((lam*(1-V@Uf.T)).max(),lam.max())*1.5
    K=null_space(np.vstack([A,z0])); B=np.column_stack([z0/np.linalg.norm(z0),K])  # y0,y' coordinates
    H=np.vstack([np.column_stack([-B,-lam]),np.column_stack([B,lam-R])])
    vert=HalfspaceIntersection(H,np.zeros(6)).intersections
    blocks.append(dict(lam=lam,B=B,vert=vert,U=Uf,V=V))
d=6; pts=[np.linalg.qr(np.random.default_rng(3).normal(size=(d,d)))[0][:,i] for i in range(nb)] if nb<=6 else None
allv=[]
for j,(bl,p) in enumerate(zip(blocks,pts)):
    a=bl['B'][:,0]; b=np.linalg.norm(bl['B'][:,1:],axis=1); tau=(a/(4*(b+np.abs(bl['lam'])+1))).min()*.5
    Q=null_space(p[None,:]); size=np.abs(bl['vert']).max(); rho=.02/size/3
    bl['T']=(p,Q,tau,rho); place=lambda y:p-rho*tau*y[...,:1]*p+rho*y[...,1:]@Q.T
    bl['place']=place; allv.append(place(bl['vert']))
W=np.vstack(allv); print("blocks",nb,"hull of",len(W),"points in dimension",d)
err=0
for bl in blocks:
    p,Q,tau,rho=bl['T']; lamU=-bl['lam'][:,None]*bl['U']     # z = lam + lamU w
    Y=bl['B'].T@lamU                                          # y = Y w
    lin=-rho*tau*np.outer(p,Y[0])+rho*Q@Y[1:]                 # x = p + lin w
    S=1/rho
    for k in range(24):
        v=np.array([np.cos(k*np.pi/12),np.sin(k*np.pi/12)])
        # max v.w : p+lin w in conv(W)
        n=len(W); Aeq=np.block([[S*(W-p).T,-S*lin],[np.ones((1,n)),np.zeros((1,2))]])
        # rescale the p-direction so that the program is well conditioned
        rot=np.vstack([p/tau,Q.T]); Aeq=np.vstack([rot@Aeq[:-1],Aeq[-1:]])
        res=linprog(np.r_[np.zeros(n),-v],A_eq=Aeq,b_eq=np.r_[np.zeros(d),1],bounds=[(0,None)]*n+[(None,None)]*2,method='highs')
        err=max(err,abs(-res.fun-(bl['V']@v).max()))
print("largest support function error over all targets: %.2e"%err)
