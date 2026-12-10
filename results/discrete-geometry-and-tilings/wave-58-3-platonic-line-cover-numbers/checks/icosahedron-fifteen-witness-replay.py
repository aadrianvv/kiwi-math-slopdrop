"""Exact fifteen-support-line construction, independently checked in Q."""
from fractions import Fraction as F
from itertools import combinations
def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
u,b,t=F(2),F(4,7),F(3,2)
v=u*(t+t*t-1)
w=b*t
p=u*u/v;g=v*b/u;h=1/(u*b);k=1/(p*w)
H=[(1,0,0),(0,1,0),(0,0,1),
   (v*b,1,v),(u*g,1,u),(p*g,1,p),(b,b*k,1),
   (1,h,v*h),(u*b,1,u),(w,w*h,1),(p*w,1,p)]
H.append(cross(cross(H[7],H[10]),cross(H[4],H[9])))
H=[tuple(map(F,a)) for a in H]
assert H[11][0]==b*H[11][2] and all(x*sum(H[11])>0 for x in H[11])
P=[(a[1]/sum(a),a[2]/sum(a)) for a in H]
assert len(set(P))==12
assert all(x>0 and y>0 and x+y<1 for x,y in P[3:])
def e(a,b):return tuple(sorted((a,b)))
E=set()
for j in range(5):
    U=j+1;V=j+6
    E.update(e(a,b) for a,b in [(0,U),(11,V),(U,(j+1)%5+1),(V,(j+1)%5+6),(U,V),(U,(j+4)%5+6)])
assert len(E)==30 and all(sum(v in e for e in E)==5 for v in range(12))
def ori(a,b,c):
    x,y=P[a];u,v=P[b];s,t=P[c]
    return (u-x)*(t-y)-(v-y)*(s-x)
def on(a,b,c):return not ori(a,b,c) and all(min(x,y)<=z<=max(x,y) for x,y,z in zip(P[a],P[b],P[c]))
lines=set()
for a,b in E:
    v=cross((*P[a],1),(*P[b],1))
    first=next(x for x in v if x)
    lines.add(tuple(x/first for x in v))
    assert all(not on(a,b,c) for c in range(12) if c not in (a,b))
for (a,b),(c,d) in combinations(E,2):
    if len({a,b,c,d})<4:continue
    assert not (ori(a,b,c)*ori(a,b,d)<0 and ori(c,d,a)*ori(c,d,b)<0)
    assert not any((on(a,b,c),on(a,b,d),on(c,d,a),on(c,d,b)))
assert len(lines)==15
if __name__=='__main__':
    print('Icosahedron: 30 edges; 15 supports; all incidence and planarity checks passed.')
    for j in range(12):
        print(j,*(str(x) for x in P[j]))
