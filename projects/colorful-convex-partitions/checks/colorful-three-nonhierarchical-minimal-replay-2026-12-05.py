"""Exact check for minimum possible number of groups with no feasible first plane cut."""
from itertools import combinations, product

def cv(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def det4(a,b,c,d):return dot(cv(sub(b,a),sub(c,a)),sub(d,a))
N=15
COL=[0]*9+[1]*2+[2]*2+[3]*2
TOTALS=(9,2,2,2)
P5=tuple(combinations(range(15),5))
def audit(X):
    totals={1:set(),2:set()}
    good=set()
    min_det=None
    for i,j,k in combinations(range(N),3):
        v=cv(sub(X[j],X[i]),sub(X[k],X[i]))
        t=dot(v,X[i])
        strict=[]
        for l,p in enumerate(X):
            if l in (i,j,k):continue
            val=dot(v,p)-t
            if val==0:return None
            min_det=abs(val) if min_det is None else min(abs(val),min_det)
            if val>0:strict.append(l)
        for bits in range(8):
            pos=strict+[l for e,l in enumerate((i,j,k)) if bits>>e&1]
            if len(pos) not in (5,10):continue
            q=len(pos)//5
            m=[sum(COL[j]==c for j in pos) for c in range(4)]
            if m[0]==3*q:
                mask=sum(1<<l for l in pos)
                totals[q].add(mask); totals[3-q].add(((1<<15)-1)^mask)
                if all(m[c]<=q and TOTALS[c]-m[c]<=3-q for c in (1,2,3)):good.add(mask)
    return min_det,{i:len(v) for i,v in totals.items()},len(good)

POINTS=[(-22, -17, -21), (18, 21, 6), (21, 13, -12), (-3, -21, -10), (8, -9, -2), (3, 13, 0), (3, 15, 16), (15, -13, -5), (22, 13, 4), (9, -16, 22), (8, -18, 20), (9, -3, 3), (9, -1, 0), (10, 0, 2), (10, -2, 3)]
GROUPS=[(0, 1, 5, 12, 13), (2, 7, 8, 9, 14), (3, 4, 6, 10, 11)]
AFFINE=[(0, 0, -994952, 14896), (2746893, -1211641, -156522, -293826), (-331368, -829033, 0, 0)]

if __name__=='__main__':
    out=audit(POINTS)
    assert out and out[2]==0
    assert sorted(j for group in GROUPS for j in group)==list(range(15))
    assert all(len(group)==5 and sum(COL[j]==0 for j in group)==3 and len(set(COL[j] for j in group))==3 for group in GROUPS)
    margin=min(dot(AFFINE[i],POINTS[r]+(100,))-dot(AFFINE[j],POINTS[r]+(100,)) for i,rs in enumerate(GROUPS) for r in rs for j in range(3) if i!=j)
    assert margin>0
    print("Nonzero smallest determinant, counts of size-correct majority-correct sides, feasible cuts:",out)
    print("All groups are regular convex cells; exact strict score margin:",margin)
