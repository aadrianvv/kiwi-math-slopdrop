"""Exhaust triangle-free binary completions of AG(3,2) direct sum a 4-circuit."""
from itertools import combinations
from verify_speyer_balanced_rank7_triangle_free_cubic import linear_map
from verify_speyer_balanced_rank7_fano_crowded import cyclic_flats
from search_negative_cubic_mixed import connected,gf2_ranks
from verify_speyer_positive_envelope import exact

cube=list(range(8,16)); B=[1,2,4,7]
base=cube+[b<<4 for b in B]
maps=[]
for j in range(3):
    maps.append([x^(1<<j) if x&8 else x for x in range(128)])
for a,b in [(0,1),(1,2)]:
    maps.append([x^(1<<a)^(1<<b) if ((x>>a)^(x>>b))&1 else x for x in range(128)])
maps.append([x^2 if x&1 else x for x in range(128)])
for j in range(3):
    p=list(range(4));p[j],p[j+1]=p[j+1],p[j]
    m=linear_map(B,p,3)
    maps.append([(x&15)|(m[x>>4]<<4) for x in range(128)])
assert all(set(f[x] for x in base)==set(base) for f in maps)

def allowable(nextra):
    forbidden=set(base)|{x^y for x,y in combinations(base,2)}
    possible=[x for x in range(1,128) if x not in forbidden]
    baseS=set(base)
    return {T for T in combinations(possible,nextra)
            if all(x^y not in baseS for x,y in combinations(T,2))
            and all(x^y!=z for x,y,z in combinations(T,3))}
def reps(todo):
    while todo:
        t=next(iter(todo)); todo.remove(t); stack=[t]
        for s in stack:
            for f in maps:
                z=tuple(sorted(f[x] for x in s))
                if z in todo:
                    stack.append(z);todo.remove(z)
        yield t,len(stack)
if __name__=="__main__":
    from sys import argv
    count=list(map(int,argv[1:])) or [2,3,4]
    for k in count:
        todo=allowable(k); n=len(base)+k; total=len(todo); ct=con=weights=0; mins=[10**9]*3
        for T,num in reps(todo):
            ct+=1;weights+=num
            R=gf2_ranks(base+list(T))
            if not connected(R):continue
            con+=1;fl=cyclic_flats(R); g=[exact(7,n,fl,i) for i in (3,4,5)]
            assert min(g)>=0,(T,g)
            mins=[min(g0,g1) for g0,g1 in zip(mins,g)]
        assert weights==total
        print(n,total,ct,con,mins,flush=True)
