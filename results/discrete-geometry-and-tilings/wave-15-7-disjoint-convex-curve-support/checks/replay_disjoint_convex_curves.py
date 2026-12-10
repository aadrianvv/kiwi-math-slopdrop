from fractions import Fraction as F
from itertools import combinations
from random import Random

def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def orient(a,b,c): return cross(sub(b,a),sub(c,a))
def edges(p): return list(zip(p,p[1:]+p[:1]))
def hull(p):
    p=sorted(set(p))
    def half(q):
        h=[]
        for x in q:
            while len(h)>1 and orient(h[-2],h[-1],x)<=0: h.pop()
            h.append(x)
        return h[:-1]
    return half(p)+half(reversed(p))
def intersect(ab,cd):
    a,b=ab; c,d=cd
    ba=sub(b,a); dc=sub(d,c); ca=sub(c,a); div=cross(ba,dc)
    if not div:
        if cross(ca,ba)==0: return 'degenerate'
        return None
    t=F(cross(ca,dc),div); u=F(cross(ca,ba),div)
    if 0<=t<=1 and 0<=u<=1:
        return t,u,(a[0]+t*ba[0],a[1]+t*ba[1])
    return None

def inside(a,ee):
    return all(orient(x,y,a)>0 for x,y in ee)

def signature_sets(e1,e2,cuts,lines,which):
    out=set()
    for i,(a,b) in enumerate(e1):
        ps=[F(0),F(1)]+[(s[0] if which==0 else s[1]) for h,j,s in cuts if (h if which==0 else j)==i]
        # Cut each boundary edge at every arrangement line to probe
        # every open cell containing a nonempty piece of the edge.
        for u,v in lines:
            x,y=orient(u,v,a),orient(u,v,b)
            if x*y<0: ps.append(F(x,x-y))
        ps=sorted(set(ps))
        for t,u in zip(ps,ps[1:]):
            s=(t+u)/2
            q=(a[0]+s*(b[0]-a[0]),a[1]+s*(b[1]-a[1]))
            if not inside(q,e2): continue
            signs=tuple(orient(x,y,q) for x,y in lines)
            if all(signs): out.add(tuple(x>0 for x in signs))
    return out

def replay():
    rng=Random(353453)
    tested=mutual=0
    for _ in range(26000):
        a=hull([(rng.randrange(101),rng.randrange(101)) for _ in range(6)])
        b=hull([(rng.randrange(-5,96),rng.randrange(-5,96)) for _ in range(6)])
        ea,eb=edges(a),edges(b)
        cuts=[]; bad=False
        for i,e in enumerate(ea):
            for j,f in enumerate(eb):
                s=intersect(e,f)
                if s=='degenerate' or (s and (s[0] in (0,1) or s[1] in (0,1))):
                    bad=True; break
                if s: cuts.append((i,j,s))
            if bad: break
        if bad or not cuts: continue
        choices=[(i,j) for i in range(len(ea)) for j in range(len(eb))
                 if all(i==h or j==z for h,z,_ in cuts)]
        if not choices: continue
        i,j=choices[0]; lines=[ea[i],eb[j]]+list(combinations([s[2] for h,z,s in cuts],2))
        sa=signature_sets(ea,eb,cuts,lines,0)
        sb=signature_sets(eb,ea,cuts,lines,1)
        assert not sa & sb
        tested+=1
        mutual+=bool(sa and sb)
    assert tested>100 and mutual>100
    print(f'PASS: {tested} intersecting-hull/disjoint-arc pairs, including {mutual} with both boundary types in overlap')

if __name__=='__main__': replay()
