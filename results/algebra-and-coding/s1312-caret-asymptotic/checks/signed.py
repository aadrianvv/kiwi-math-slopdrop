from itertools import permutations, product
from math import prod
shape = (2,2,1,1)
cells = [(i,j) for i,a in enumerate(shape) for j in range(a)]
pos = {ij:t for t,ij in enumerate(cells)}
def sign(p):
    return (-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def tabloids(reflect):
    cols = [[pos[i,a-1-j if reflect else j] for i,a in enumerate(shape) if j<a]
            for j in range(shape[0])]
    out = {}
    for ps in product(*(list(permutations(range(len(c)))) for c in cols)):
        word = [None]*6
        for c,p in zip(cols,ps):
            for j,l in enumerate(p):
                word[c[l]] = j
        assert tuple(word) not in out
        out[tuple(word)] = prod(sign(p) for p in ps)
    return out
def cycle(g):
    seen = set(); lengths = []
    for i in range(6):
        if i not in seen:
            t=0
            while i not in seen:
                seen.add(i); t+=1; i=g[i]
            lengths.append(t)
    return tuple(sorted(lengths,reverse=True))
def inner(Q,g,R):
    return sum(s*Q.get(tuple(word[j] for j in g),0) for word,s in R.items())
p,q = tabloids(False),tabloids(True)
chi = {(1,1,1,1,1,1):16, (5,1):1, (3,3):-2, (3,1,1,1):-2}
G=F=0
for g in permutations(range(6)):
    c=chi.get(cycle(g),0)
    G += c*inner(p,g,p)*inner(q,g,q)
    F += c*inner(p,g,q)*inner(q,g,p)
assert (G+F, G-F) == (25600,76800)
