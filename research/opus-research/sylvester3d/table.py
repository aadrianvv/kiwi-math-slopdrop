#!/usr/bin/env python3
"""Exploration: S(K)/S(tetrahedron) for some polytopes, stochastic, with standard errors."""
import numpy as np, itertools, sys
from ascent import S,MT
import ascent; ascent.rng=np.random.default_rng(5)
tri=np.array([[1,0],[-.5,3**.5/2],[-.5,-3**.5/2]]);sq=np.array([[1,0],[0,1],[-1,0],[0,-1.]])
lay=lambda B,z,s=1:np.c_[s*B,np.full(len(B),float(z))]
tet=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1.]])
B={'tetrahedron':tet,'square pyramid':np.vstack([lay(sq,0),[[0,0,1]]]),
'triangular bipyramid':np.vstack([lay(tri,0),[[0,0,1],[0,0,-1]]]),'triangular prism':np.vstack([lay(tri,0),lay(tri,1)]),
'antiprism/octahedron':np.vstack([np.eye(3),-np.eye(3)]),'cube':np.array(list(itertools.product((-1,1),repeat=3)),float),
'pentagonal pyramid':np.vstack([lay(np.array([[np.cos(t),np.sin(t)] for t in 2*np.pi*np.arange(5)/5]),0),[[0,0,1]]]),
'wedge (roof: square base, ridge)':np.array([[1,1,0],[1,-1,0],[-1,1,0],[-1,-1,0],[1,0,1],[-1,0,1.]])}
for s in (.1,.25,.5,.75): B[f'triangular frustum {s}']=np.vstack([lay(tri,0),lay(tri,1,s)])
for s in (.02,.05,.1,.2): B[f'tetrahedron, one vertex cut at depth {s}']=np.vstack([tet[1:],*[(1-s)*tet[0]+s*tet[i] for i in (1,2,3)]])
for s in (.02,.05,.1,.2): B[f'tetrahedron, facet-centre cap height {s}']=np.vstack([tet,(tet[1:].mean(0))*(1+4*s)])
for s in (.05,.1,.2): B[f'tetrahedron, all vertices cut {s}']=np.array([(1-s)*tet[i]+s*tet[j] for i in range(4) for j in range(4) if i!=j])
for s in (.05,.1,.2): B[f'tetrahedron, edge replaced: vertex split along edge {s}']=np.vstack([tet[1:],tet[0]+s*(tet[0]-tet[1]),tet[0]+s*(tet[0]-tet[2])])
for k,P in B.items():
    m,e=S(P,20000000);print(f'{k:55s} {m:.6f} +- {e:.6f}   ratio {m/MT:.5f} +- {e/MT:.5f}',flush=True)
