import pickle,sys
from mpmath import mp,mpf
mp.dps=40
N=int(sys.argv[1]);q={k:mpf(v) for k,v in pickle.load(open(f'q{N}.pkl','rb')).items()}
worst=(9,)
con={}
for n in range(4,N+1):
  for d in range(1,n-1):
    g=lambda k:q.get((n,d,k),mpf(0))
    for k in range(1,n//2+1):
      r=g(k)**2/(g(k-1)*g(k+1)) if g(k-1)>0 else None
      if r is not None:
        L=mp.log(r)
        if L<worst[0]: worst=(L,n,d,k)
        if L<=0: print('VIOL',n,d,k,L)
      c=2*g(k)-g(k-1)-g(k+1)
      if c<0: con.setdefault(n-d,[]).append((n,d,k))
print('worst',worst)
for e in sorted(con): print(e,len(con[e]),con[e][:4],con[e][-1])
