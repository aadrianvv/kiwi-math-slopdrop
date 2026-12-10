"""Exact signed Pluecker certificate verifier. No LP, search, or floats."""
import json
from pathlib import Path
from collections import defaultdict,deque
from search_lambda_signs import lambda_sphere,fs,link

def sign(args):
    return (-1)**sum(a>b for i,a in enumerate(args) for b in args[i+1:])

def orientation(F):
    # Independent ridge-incidence rule, explicitly checks consistency.
    F={tuple(sorted(f)) for f in F}; I=defaultdict(list)
    for f in F:
        for i,x in enumerate(f):
            I[f[:i]+f[i+1:]].append((f,(-1)**i))
    adj=defaultdict(list)
    for pairs in I.values():
        ((a,x),(b,y))=pairs
        adj[a].append((b,-x*y))
        adj[b].append((a,-x*y))
    start=min(F)
    q=deque([start]); out={start:1}
    while q:
        u=q.popleft()
        for v,s in adj[u]:
            vsg=out[u]*s
            if v in out: assert out[v]==vsg
            else: out[v]=vsg; q.append(v)
    assert set(out)==F
    return out

def verify(data):
    d,n=data['dimension'],data['n']
    F=lambda_sphere(d,n); G=lambda_sphere(d,n+1)
    ori=orientation(F); org=orientation(G)
    assert len({ori[tuple(sorted(f))]*org[tuple(sorted(f))] for f in F&G})==1
    alpha=()
    by=defaultdict(list)
    vertices=set.union(set(),*F)
    def relation(a,b):
        seen={a:1};q=deque([a])
        while q:
            u=q.popleft()
            if u==b: return seen[u]
            for v,s in by[u]:
                ns=seen[u]*s
                if v not in seen: seen[v]=ns;q.append(v)
                else: assert ns==seen[v]
        return 0
    def connect(a,b,sg):
        prior=relation(a,b)
        assert not prior or prior==sg
        if not prior: by[a].append((b,sg)); by[b].append((a,sg))
    def relation_rule(msg,terminal=False):
        assert msg[0]=='relation'
        _,terms,k=msg
        terms=[(tuple(a),tuple(b),d) for a,b,d in terms]
        assert all(len(a)==len(b)==d0+2 for a,b,_ in terms for d0 in (d,))
        allsets=[set(x) for a,b,_ in terms for x in (a,b)]
        I=tuple(sorted(set.intersection(*allsets)))
        ext=sorted(set.union(*allsets)-set(I))
        assert len(I)==d and len(ext)==4 and set(ext)|set(I)<=vertices
        a,b,c,e=ext
        def term(a,b,c,e,sg):
            l,r=I+(a,b),I+(c,e)
            return tuple(sorted(l)),tuple(sorted(r)),sg*sign(l)*sign(r)
        assert terms==[term(a,b,c,e,1),term(a,c,b,e,-1),term(a,e,b,c,1)]
        x,y=(relation(a,b)*sg for h,(a,b,sg) in enumerate(terms) if h!=k)
        assert x and x==y
        a,b,m=terms[k]
        required=-x*m
        if terminal:
            assert relation(a,b)==-required
        else:
            connect(a,b,required)
    for msg in data['premises']:
        if msg[0]=='facet':
            _,f,v=msg;f=tuple(f)
            assert fs(f) in F&G and v in vertices-fs(f)
            args=f+(v,)
            connect(tuple(sorted(args)),alpha,ori[f]*sign(args))
        else:
            relation_rule(msg)
    relation_rule(data['final'],True)
    return len(F),len(F&G),len(data['premises'])+1

data=json.loads(Path(__file__).with_name('LAMBDA-CERTIFICATES.json').read_text())
for c in data:
    print('d,n=',(c['dimension'],c['n']),'facets, retained facets, exact certificate steps=',verify(c))
# These are sample consequences of the source's odd last-edge and even
# last-triangle link identities; no infinite conclusion inferred from checks.
for d in range(5,9):
    for n in range(d+1,d+4):
        shift=2 if d%2 else 3
        assert link(lambda_sphere(d,n),set(range(n+3-shift,n+3)))==lambda_sphere(d-shift,n-shift)
print('Both independent sign certificates and 12 source-link identity checks passed')
