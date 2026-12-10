from itertools import product
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from scan_weighted_ehrhart_polygons import check,hull
G=list(product(range(3),repeat=2))
polys={tuple(hull([G[i] for i in range(len(G)) if mask>>i&1])) for mask in range(1,1<<len(G))}
polys={P for P in polys if len(P)>=3}
checks=0
for P in sorted(polys):
    for u,v in [(1,0),(0,1),(1,1),(1,2),(2,1),(-1,1),(2,-1)]:
        ws=[u*a+v*b for a,b in P]
        exp=sorted(list(set(ws))+[b for b in (min(ws),max(ws)) if ws.count(b)==2])
        kept,H=check(list(P),u,v)
        assert sorted(kept)==exp,(P,u,v,kept,exp)
        good=not any(c<0 for h in H for c in h.values())
        expected=(len(P)==3 or (len(P)==4 and len(set(ws))==3
            and ws.count(min(ws))==ws.count(max(ws))==1))
        assert good==expected,(P,u,v,kept,H)
        checks+=1
print(len(polys),'polygons,',checks,'exact weighted numerator and denominator checks passed')
