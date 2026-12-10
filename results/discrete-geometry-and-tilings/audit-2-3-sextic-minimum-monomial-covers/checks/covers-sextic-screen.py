from itertools import combinations_with_replacement
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix
import sys
n=int(sys.argv[1]); sec=float(sys.argv[2]) if len(sys.argv)>2 else 60
Q=list(combinations_with_replacement(range(n),5)); qind={q:i for i,q in enumerate(Q)}
S=list(combinations_with_replacement(range(n),6))
B=lil_matrix((len(Q),len(S)))
for j,e in enumerate(S):
 for i in [i for i in range(6) if i==0 or e[i]!=e[i-1]]:
  B[qind[e[:i]+e[i+1:]],j]=1
T=sum(sum(e)%n==1 for e in S)
if len(sys.argv)>3:
 # Restrict to a neighborhood of exceptional blocks (not a proof of nonexistence).
 k=int(sys.argv[3])
 star={q:tuple(sorted((*q,(1-sum(q))%n))) for q in Q}
 balls={e:0 for e in S if sum(e)%n==1 and max(Counter(e).values())>=3 and all(v%2==0 for v in Counter(e).values()) or sum(e)%n==1 and all(v%3==0 for v in Counter(e).values())}
 seed=set(balls)
 for z in range(k):
  qset={e[:i]+e[i+1:] for e in seed for i in range(6)}
  neigh={tuple(sorted((*q,i))) for q in qset for i in range(n)}
  seed={star[e[:i]+e[i+1:]] for e in neigh for i in range(6)}
  for e in seed:
   balls.setdefault(e,z+1)
 add=neigh
 keep=[j for j,e in enumerate(S) if e in balls or e in add]
 fix=[e for e in S if sum(e)%n==1 and e not in balls]
 bad={qind[e[:i]+e[i+1:]] for e in fix for i in range(6)}
 B=B.tocsr()[[i for i in range(len(Q)) if i not in bad],:][:,keep].tocsc()
 S=[S[j] for j in keep]
 T-=len(fix)
else:
 B=B.tocsc(); fix=[]
print(n, B.shape,T,flush=True)
B=B.astype(float)
from scipy.sparse import vstack
C=vstack([B,np.ones((1,len(S)))],format='csc')
constraints=LinearConstraint(C,[1]*B.shape[0]+[-np.inf],[np.inf]*B.shape[0]+[T-1])
r=milp(np.zeros(len(S)),integrality=np.ones(len(S)),bounds=Bounds(0,1),constraints=constraints,options={'time_limit':sec,'disp':True})
print(r,flush=True)
if r.x is not None:
 E=[e for e,v in zip(S,r.x) if v>.5]+fix
 if len(E)<T+len(fix) and {e[:i]+e[i+1:] for e in E for i in range(6)}==set(Q):
  print('CERT',E)
