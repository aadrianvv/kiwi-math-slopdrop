from itertools import product
import numpy as np
for n,k in [(4,4),(5,5),(6,6),(7,6)]:
    d,m=k-1,n-k+1
    V=np.array(list(product(range(3),repeat=n)),dtype=np.int16)
    pts,aux=V[:,:d],V[:,d:]
    s,z=pts.sum(axis=1)%3,pts[:,0]
    labels=list(product(range(3),repeat=m))
    U=lambda x,y: ((x==0)&((y==0)|(y==1)))|((x==1)&(y==1))
    fibre=lambda c: (aux==c).all(axis=1)
    A=fibre(labels[0])&U(s,-z%3)
    B=fibre(labels[0])&U((s+1)%3,-z%3)
    for i in range(1,d,2):
        u=U(pts[:,i],pts[:,i+1]) if i+1<d else pts[:,i]==0
        block=fibre(labels[(i+1)//2])&u
        A|=block
        B|=block
    phased=[]
    for xi in V:
        a=np.bincount((V[A]@xi)%3,minlength=3)
        b=np.bincount((V[B]@xi)%3,minlength=3)
        if np.all(a==a[0]):
            assert np.all(b==b[0])
            continue
        assert a.sum()==b.sum()
        phases=[j for j in range(3) if np.array_equal(np.roll(a,-j),b)]
        assert len(phases)==1
        if np.any(xi) or phases[0]:
            phased.append((*map(int,xi),phases[0]))
    ext=np.array(list(product(range(3),repeat=n+1)),dtype=np.int16)
    powers=3**np.arange(n,-1,-1,dtype=np.int32)
    transitions=np.array([((ext+q)%3)@powers for q in map(np.array,phased)])
    reached={0}
    steps=0
    while 1 not in reached and 2 not in reached:
        steps+=1
        reached|=set(transitions[:,list(reached)].flat)
    print(n,k,len(phased),int(A.sum()),steps)
    assert steps==k
