import numpy as np
rng=np.random.default_rng(3)
for n in (1000,3000,9000,27000):
    c=[];cl=[]
    for rep in range(40 if n<20000 else 12):
        B=np.concatenate([[0],np.cumsum(rng.normal(size=n))]).astype(np.float32)
        U=np.zeros(n+1,bool)
        for h in range(1,n+1):
            d=B[h:]-B[:n+1-h]
            # cheap test
            if d[0]>0: U[h]=d.min()>0
            else: U[h]=d.max()<0
        comp=np.sum(U[1:]&~U[:-1]); c.append(comp)
        H=np.max(np.where(~U)[0]); w=n//10
        cl.append(np.sum(U[H-w:H]&~U[H-w-1:H-1]))
    print(n,'mean #gaps',np.mean(c),'median',np.median(c),'min',min(c),'gaps within 0.1 left of H:',np.mean(cl),flush=True)
