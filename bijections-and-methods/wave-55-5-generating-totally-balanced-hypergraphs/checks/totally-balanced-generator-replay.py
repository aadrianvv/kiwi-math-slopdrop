import importlib.util
import itertools
from pathlib import Path
src=Path(__file__).resolve().with_name("generate_totally_balanced.py")
spec=importlib.util.spec_from_file_location("gen",src)
mod=importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)

def has_special_cycle(H,n):
    for S in range(1,1<<n):
        if S.bit_count()<3: continue
        masks={S&e for e in H if (S&e).bit_count()==2}
        parent=list(range(n))
        def root(i):
            while parent[i]!=i: i=parent[i]
            return i
        for A in masks:
            a=(A&-A).bit_length()-1; b=A.bit_length()-1
            r,s=root(a),root(b)
            if r==s: return True
            parent[r]=s
    return False

for n in range(5):
    m=(1<<n)-1
    want={frozenset(j+1 for j in range(m) if h>>j&1) for h in range(1<<m)
          if not has_special_cycle([j+1 for j in range(m) if h>>j&1],n)}
    seq=list(mod.generate(n)); seen=set(seq)
    assert len(seq)==len(seen) and seen==want
    assert max(map(len,seq))==n*(n+1)//2
    reps=[h for h in seq if tuple(sorted(h))==mod.normalized_label(h,n)]
    assert len(reps)==len({mod.normalized_label(h,n) for h in seq})
    print(f"n={n}: all {1<<m} hypergraphs checked, {len(seq)} labeled and {len(reps)} unlabeled totally balanced outputs")
for H in itertools.islice(mod.generate(6),10000):
    assert not has_special_cycle(H,6)
print("First 10,000 labeled n=6 outputs also have no special cycle.")
