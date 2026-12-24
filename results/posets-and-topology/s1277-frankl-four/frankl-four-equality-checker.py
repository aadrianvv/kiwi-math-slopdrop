"""Frankl--Ota--Tokushige, order four, equality classification. Python 3.10+, standard library."""
from itertools import combinations
from math import comb
from collections import defaultdict

def bits(x):
    while x:
        y = x & -x
        yield y.bit_length()-1
        x -= y

def mask(indices):
    return sum(1 << i for i in indices)

def sets(X, k):
    return [mask(I) for I in combinations(bits(X), k)]

def iso(A, B):
    n = len(A)
    f = [-1]*n
    def extend(i, free):
        if i == n:
            return True
        for j in bits(free):
            if A[i].bit_count() != B[j].bit_count():
                continue
            if any(((A[i] >> l) ^ (B[j] >> f[l])) & 1 for l in range(i)):
                continue
            f[i] = j
            if extend(i+1, free ^ (1 << j)):
                return True
        return False
    return extend(0, (1 << n)-1)

def links(k):
    # First k vertices cover H. Sort remaining nonempty neighborhoods.
    A = (1 << k)-1
    seen = defaultdict(list)
    def generate(c, H, deg, least):
        if min(deg) > 0 and len(H) >= max(3, 6-k):
            yield c, H
        if c == k*(6-k):
            return
        for s in range(least, A+1):
            d = [v+((s >> i) & 1) for i,v in enumerate(deg)]
            if max(d) <= 4:
                yield from generate(c+1, H+[(1 << c) | (1 << i) for i in bits(s)], d, s)
    for j in range(comb(k,2)+1):
        for start in combinations(sets(A,2), j):
            d = [sum((e >> i) & 1 for e in start) for i in range(k)]
            for c,H in generate(k, list(start), d, 1):
                X = (1 << c)-1
                # Minimal completion to a cover with prescribed part s on A
                covers = []
                for s in range(A+1):
                    if any(not e & s for e in start):
                        continue
                    u = s
                    for e in H:
                        if not e & s:
                            u |= e & ~A
                    if u.bit_count() <= 4:
                        covers.append(u)
                if min(u.bit_count() for u in covers) < k:
                    continue
                avoid = sets(X,1)+[w for w in sets(X,2) if w not in H]
                if any(all(u & e for u in covers) for e in avoid):
                    continue
                adj = [sum(e ^ v for e in H if e & v) for v in sets(X,1)]
                bucket = seen[tuple(sorted(t.bit_count() for t in adj))]
                if any(iso(B, adj) for B in bucket):
                    continue
                bucket.append(adj)
                yield c,H

def exceeds(A,B,D,limit):
    # Matching of disjoint triples between two copies
    if limit < 0:
        return True
    owner = [-1]*len(D)
    def augment(i):
        nonlocal free
        while D[i] & free:
            w = D[i] & free
            j = (w & -w).bit_length()-1
            free ^= 1 << j
            if owner[j] < 0 or augment(owner[j]):
                owner[j] = i
                return True
        return False
    for i in bits(A):
        free = B
        if augment(i):
            limit -= 1
            if limit < 0:
                return True
    return False


def examples():
    # FOT: three triples, first two points in each marked
    A = [7,56,448]
    P = [3,24,192]
    F = {v | (1 << x) for i,v in enumerate(A) for x in bits(P[(i+1)%3])}
    F |= {512|t for t in sets(511,3) if all(t & v for v in F)}
    # X=bits 7,8,9; Y=bits 4,5,6; Z=bits 0,1,2,3; D=bits 0,1
    H = [3]+[x|y for x in sets(15,1) for y in sets(112,1)]
    M = {15,113,114} | {u|h for u in sets(896,2) for h in H}
    for G in (F,M):
        if len(G) != 42 or not all(e&f for e in G for f in G):
            raise RuntimeError("invalid construction")
        if any(all(t&e for e in G) for t in sets(1023,3)):
            raise RuntimeError("three-cover")
        for v in sets(1023,1):
            link = {e^v for e in G if e&v}
            seen = {next(iter(link))}
            while seen != link:
                extra = {t for t in link-seen if any(not t&s for s in seen)}
                if not extra:
                    raise RuntimeError("disconnected link")
                seen |= extra
    return F,M

def recognized(F, model):
    # Explicit isomorphism search preserving vertex degrees
    V = sets(1023,1)
    degrees = {x: sum(bool(x&e) for e in model) for x in V}
    src = sorted(V,key=lambda x:-sum(bool(x&e) for e in F))
    adj = [[y for y in V if degrees[y]==sum(bool(x&e) for e in F)] for x in src]
    f = {}
    def go(i, free):
        if i == 10:
            return {sum(f[x] for x in src if e&x) for e in F} == model
        for y in adj[i]:
            if free&y:
                f[src[i]] = y
                if go(i+1,free^y):
                    return True
        return False
    return go(0,1023)

models = examples()

def verify(k,c,H,z,count):
    p = len(H)
    cap = p if k == 2 else max(8,p)
    X = (1 << (c+z))-1
    V,P,T = (sets(X,j) for j in (1,2,3))
    K = [w for w in sets(X,4) if all(w & e for e in H)]
    def idx(Y, s, contains=False):
        if contains:
            return mask(i for i,t in enumerate(Y) if (s & t) == s)
        return mask(i for i,t in enumerate(Y) if not s & t)
    # D,F,B: masks disjoint from one triple or one possible K-edge
    D = [idx(T,t) for t in T]
    F = [idx(T,w) for w in K]
    B = [idx(K,w) for w in K]
    allK = (1 << len(K))-1
    miss = [idx(K,e) for e in P if e not in H]
    pair = [(idx(T,e,True),idx(K,e,True)) for e in P if e not in H]
    each = [idx(T,e) for e in H] + [idx(T,v,True) for v in V[c:]]
    U = mask(i for i,t in enumerate(T) if all(t & e for e in H))
    budget = [(idx(T,v,True),cap-sum(bool(e & v) for e in H)) for v in V]
    guards = [(idx(K,w,True),4) for w in T]
    guards += [(idx(K,w,True),cap-int(w in H)) for w in P]
    guards = [(w,b) for w,b in guards if w.bit_count() > b]
    centers = [(idx(K,e,True),e) for e in H] if k == 2 else []

    # S chosen K-edges, A undecided K-edges, t allowed triples for either side
    def possible(S,A,t):
        side = sum(min((t & v).bit_count(),b) for v,b in budget)//3
        if 2*side + p + (S|A).bit_count() < 42:
            return False
        if any((w & S).bit_count() > b for w,b in guards):
            return False
        for w,e in centers:
            r = w & S
            if r.bit_count() > 3:
                return False
            if r.bit_count() > 1:
                common = X ^ e
                for i in bits(r):
                    common &= K[i]
                if not common:
                    return False
        for i in bits(allK ^ (S|A)):
            if not (S|A) & B[i] and not F[i] & t:
                return False
        return True


    # Include/exclude any residual disjoint pair until all allowed triples cross.
    def finish(L,R,S,target):
        count[5] += 1
        size = L.bit_count()+R.bit_count()
        if size < target:
            return
        best = -1
        for i in bits(L):
            v = (R&D[i]).bit_count()
            if v > best:
                a,best = i,v
        if best>0:
            finish(L ^ (1 << a),R,S,target)
            # either omit a or keep a and omit all its opponents
            finish(L,R & ~D[a],S,target)
            return
        if size != target or c+z != 8:
            raise RuntimeError("unexcluded",k,c,z,H,S,L,R,target,size)
        a,b = 1 << (c+z), 2 << (c+z)
        edges = [a|b|e for e in H] + [K[i] for i in bits(S)]
        edges += [a|T[i] for i in bits(L)] + [b|T[i] for i in bits(R)]
        for i,M in enumerate(models):
            if recognized(edges,M):
                count[6+i] += 1
                return
        raise RuntimeError("unrecognized",k,c,z,H,S,L,R,target,size,edges)

    # L,R allowed (including already chosen G,J); l,r,u unsatisfied clauses
    def sides(S,L,R,G,J,l,r,u,target):
        count[3] += 1
        lim = L.bit_count()+R.bit_count()-target
        if lim < 0 or any((G&v).bit_count()>w or (J&v).bit_count()>w for v,w in budget):
            return
        # Quick greedy matching, before full matching at a leaf
        free = R
        lost = 0
        for i in bits(L):
            w = D[i] & free
            if w:
                free -= w & -w
                lost += 1
                if lost > lim:
                    return
        best = len(T)*2+1
        a = b = 0
        for w in l:
            size = (w & L).bit_count()
            if size < best:
                a,b,best = w & L,0,size
        for w in r:
            size = (w & R).bit_count()
            if size < best:
                a,b,best = 0,w & R,size
        for w in u:
            size = (w & L).bit_count()+(w & R).bit_count()
            if size < best:
                a,b,best = w & L,w & R,size
        if best == 0:
            return
        if not (a|b):
            if not exceeds(L,R,D,lim):
                count[4] += 1
                finish(L,R,S,target)
            return
        for i in bits(a):
            y = 1 << i
            sides(S,L, R & ~D[i] & ~(U&y), G|y, J, [w for w in l if not w&y],
                  r, [w for w in u if not w&y], target)
            L ^= y
        for i in bits(b):
            y = 1 << i
            sides(S,L & ~D[i] & ~(U&y), R, G, J|y, l,
                  [w for w in r if not w&y], [w for w in u if not w&y], target)
            R ^= y

    def search(S,A,t,req):
        count[1] += 1
        if 2*t.bit_count() + p + (S|A).bit_count() < 42:
            return
        if req:
            choices = min((w & A for w in req),key=int.bit_count)
            if not choices or (k == 2 and not possible(S,A,t)):
                return
        else:
            while True:
                old = t
                for w in each:
                    if not w & t:
                        return
                    h = t
                    for i in bits(w&t):
                        h &= D[i]
                        if not h:
                            break
                    t &= ~h
                if t == old:
                    break
            both = [w for w,v in pair if not v & (S|A)]
            if any(not w&t for w in both) or not possible(S,A,t):
                return
            target = 42-p-S.bit_count()
            lim = 2*t.bit_count()-target
            if exceeds(t,t,D,lim+A.bit_count()):
                return
            if possible(S,0,t) and not exceeds(t,t,D,lim):
                count[2] += 1
                both = [w for w,v in pair if not v&S]
                both += [F[i] for i in bits(allK^S) if not B[i]&S]
                both += [D[i] for i in bits(U&t)]
                sides(S,t,t,0,0,each,each,both,target)
            choices = A
        for i in bits(choices):
            y = 1 << i
            A ^= y
            search(S|y, A & ~B[i], t & ~F[i], [w for w in req if not w&y])
    search(0,allK,(1 << len(T))-1,miss)

for k in (4,3,2):
    count = [0]*8
    for c,H in links(k):
        if k == 2:
            twos = [u for u in sets((1 << c)-1,2) if all(u & e for e in H)]
            top = 3 + sum(1 if u in H else 6-c for u in twos)
        else:
            top = 1 if k == 4 else (4 if len(H)==3 else 3)
        for z in range(max(0,7-c),top+1):
            N = c+z+2
            if k == 2:
                C = comb(N,2)
                if 4*C*min(4*len(H),(N-1)*len(H)//3) < 41*C+1008:
                    continue
            count[0] += 1
            verify(k,c,H,z,count)
    print(k,*count,flush=True)
