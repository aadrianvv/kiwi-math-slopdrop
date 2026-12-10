from collections import Counter
from itertools import permutations, combinations

def flatten(p):
    remaining=set(p); cycles=[]
    while remaining:
        a=max(remaining); block=[]; b=a
        while b in remaining:
            block.append(b); remaining.remove(b); b=p[b-1]
        assert b==a
        cycles.append(tuple(block))
    return sum(reversed(cycles),())

def unflatten(p):
    runs=[]; largest=0
    for a in p:
        if a>largest:
            largest=a; runs.append([])
        runs[-1].append(a)
    out=[0]*len(p)
    for run in runs:
        for i,a in enumerate(run):
            out[a-1]=run[(i+1)%len(run)]
    return tuple(out)

def orbit(p):
    q=p
    out=[]
    while not out or q!=p:
        out.append(q); q=flatten(q)
    return out

def avoids123(p): return not any(x<y<z for x,y,z in combinations(p,3))

def run(n, ks):
    all_hist, hist=Counter(),Counter()
    for p in permutations(range(1,n+1)):
        assert unflatten(flatten(p))==p
        d=len(orbit(p))
        all_hist[d]+=1
        if avoids123(p): hist[d]+=1
    print(n, 'all fixed-order histogram', sorted(all_hist.items()))
    print(n, '123-avoiding fixed-order histogram', sorted(hist.items()))
    result=tuple(sum(v for d,v in hist.items() if k%d==0) for k in ks)
    print(n, ks, result)
    return result

assert run(3,(1,3,3,9))==(2,5,5,5)
assert run(7,(1,7,3,21))==(0,0,0,2)
w=(4,3,2,1,7,6,5)
assert avoids123(w) and len(orbit(w))==21
print('n=7 orbit:', ' -> '.join(''.join(map(str,p)) for p in orbit(w)))
