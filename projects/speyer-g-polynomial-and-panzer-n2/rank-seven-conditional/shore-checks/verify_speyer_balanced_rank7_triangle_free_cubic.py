"""Finite residual check using Fano-dual plus a four-circuit on 11 points."""
from itertools import combinations
from verify_speyer_balanced_rank7_fano_crowded import construction, cyclic_flats
from search_negative_cubic_mixed import connected,gf2_ranks
from verify_speyer_positive_envelope import exact

D=[p>>3 for p in construction(0)[7:]]
B=[1,2,4,7]
base=D+[b<<4 for b in B]
assert len(set(base))==11 and gf2_ranks(base)[-1]==7

def linear_map(A,perm,r):
    V=gf2_ranks(A)
    pivot=next(S for S in range(len(V)) if S.bit_count()==r and V[S]==r)
    image={0:0}
    for i,a in enumerate(A):
        if not pivot>>i&1:continue
        image.update({x^a:y^A[perm[i]] for x,y in tuple(image.items())})
    assert len(image)==1<<r and all(image[a]==A[perm[i]] for i,a in enumerate(A))
    return image

maps=[]
for a,b in [(0,1),(1,2)]:
    def g(x):
        return x^(1<<a)^(1<<b) if ((x>>a)^(x>>b))&1 else x
    m=linear_map(D,[g(x)-1 for x in range(1,8)],4)
    maps.append([m[x&15]|(x&112) for x in range(128)])
def tr(x):return x^2 if x&1 else x
m=linear_map(D,[tr(x)-1 for x in range(1,8)],4)
maps.append([m[x&15]|(x&112) for x in range(128)])
for a in range(3):
    p=list(range(4));p[a],p[a+1]=p[a+1],p[a]
    m=linear_map(B,p,3)
    maps.append([(x&15)|(m[x>>4]<<4) for x in range(128)])
assert all(set(f[x] for x in base)==set(base) for f in maps)

def allowable(nextra=3):
    forbidden=set(base)|{x^y for x,y in combinations(base,2)}
    possible=[x for x in range(1,128) if x not in forbidden]
    baseS=set(base)
    return {T for T in combinations(possible,nextra)
            if all(x^y not in baseS for x,y in combinations(T,2))
            and all(x^y!=z for x,y,z in combinations(T,3))}

def orbit_reps(todo):
    while todo:
        t=next(iter(todo)); todo.remove(t); stack=[t]
        for s in stack:
            for f in maps:
                z=tuple(sorted(f[x] for x in s))
                if z in todo:
                    stack.append(z);todo.remove(z)
        yield t,len(stack)

def score(job):
    T,_=job
    R=gf2_ranks(base+list(T))
    if not connected(R):return None
    fl=cyclic_flats(R); n=len(base)+len(T)
    g=[exact(7,n,fl,j) for j in (3,4,5)]
    assert all(v>=0 for v in g),(T,g)
    return g,len(fl)

if __name__=="__main__":
    import sys
    from multiprocessing import Pool
    nextra=int(sys.argv[1]) if len(sys.argv)>1 else 3
    todo=allowable(nextra);total=len(todo)
    print("base",base,"valid extensions",total,flush=True)
    jobs=list(orbit_reps(todo))
    print("orbit representatives",len(jobs),flush=True)
    ct=len(jobs);con=0;minima=[10**9]*3;weights=sum(a for _,a in jobs);maxflats=0
    worker_count=int(sys.argv[2]) if len(sys.argv)>2 else 1
    if worker_count==1:
        stream=map(score,jobs)
        for out in stream:
            if out is None:continue
            g,nflat=out
            con+=1; maxflats=max(maxflats,nflat)
            minima=[min(x,y) for x,y in zip(minima,g)]
    else:
        with Pool(worker_count) as pool:
            for out in pool.imap_unordered(score,jobs,chunksize=8):
                if out is None:continue
                g,nflat=out
                con+=1; maxflats=max(maxflats,nflat)
                minima=[min(x,y) for x,y in zip(minima,g)]
                if con%250==0:print("evaluated",con,"minima",minima,flush=True)
    assert weights==total
    print("orbits",ct,"connected orbits",con,"minimum g3,g4,g5",minima,"max cyclic flats",maxflats)
