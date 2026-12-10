"""Exact proof replay. No dependencies; uses integer cross and dot products.

Color order A indices 0..23, B 24..29, C 30..34, D 35..39.
Run python on this file to verify the two geometric conclusions.
"""
from itertools import combinations

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def audit(X):
    n=len(X)
    assert n==40
    col=[0]*24+[1]*6+[2]*5+[3]*5
    totals=(24,6,5,5)
    strict_hist={q:set() for q in range(1,8)}
    feasible=set()
    min_det=None
    for i,j,k in combinations(range(n),3):
        normal=cross(diff(X[j],X[i]),diff(X[k],X[i]))
        t=dot(normal,X[i])
        strict=[]
        for l,p in enumerate(X):
            if l in (i,j,k):continue
            s=dot(normal,p)-t
            if s==0:
                return ('not general position',(i,j,k,l))
            min_det=abs(s) if min_det is None else min(abs(s),min_det)
            if s>0:strict.append(l)
        cc=[sum(col[z]==c for z in strict) for c in range(4)]
        for bits in range(8):
            cut=strict+[l for e,l in enumerate((i,j,k)) if bits>>e&1]
            if len(cut)%5 or not 5<=len(cut)<=35:continue
            q=len(cut)//5
            m=cc.copy()
            for e,l in enumerate((i,j,k)):
                if bits>>e&1:m[col[l]]+=1
            if m[0]==3*q:
                mask=sum(1<<l for l in cut)
                strict_hist[q].add(mask)
                strict_hist[8-q].add(((1<<n)-1)^mask)
                if all(m[c]<=q and totals[c]-m[c]<=8-q for c in (1,2,3)):
                    feasible.add(min(mask,((1<<n)-1)^mask))
    return {'min_determinant':min_det,'cuts_with_exact_size_and_maj_counts':{q:len(v) for q,v in strict_hist.items()},'feasible_count':len(feasible)}


POINTS = [
    (-1058, 919, -1620),
    (-3127, 1680, -318),
    (5461, 1020, -2829),
    (-593, -1462, 653),
    (1534, 159, -2063),
    (-344, 1668, -363),
    (617, 384, 1825),
    (-465, -1322, 1522),
    (-2192, -693, 14),
    (-608, 941, -1816),
    (1449, 4196, -2202),
    (3854, -3585, 2096),
    (1051, 353, -1931),
    (1781, -3621, 1830),
    (-2001, 4280, -650),
    (-892, 887, 195),
    (2393, -5357, 6898),
    (-18, -1947, -443),
    (-308, -5477, 651),
    (3081, -2401, -833),
    (590, 1943, -80),
    (-1564, 1015, -851),
    (-2154, 228, -1279),
    (604, -231, 626),
    (-319, 739, 706),
    (4799, -249, 4295),
    (-49, 776, 385),
    (8, 4805, 5417),
    (-2628, 2522, 1223),
    (-1458, 1891, 962),
    (991, 110, 847),
    (63, -74, -50),
    (34, 11, 11),
    (201, 146, 254),
    (318, 56, -345),
    (-991, -185, -166),
    (-72, -42, 22),
    (-33, -53, 4),
    (-20, -343, -382),
    (21, -163, -114),
]

GROUPS=[[11, 13, 19, 25, 30], [6, 16, 23, 27, 37], [3, 7, 17, 24, 36], [1, 8, 18, 28, 35], [0, 9, 22, 31, 39], [2, 4, 12, 34, 38], [5, 10, 20, 26, 33], [14, 15, 21, 29, 32]]
SCORES=[[767, -606, 840, -4], [697, -621, 847, 42], [40, -812, 931, 0], [0, -820, 914, -34], [816, 0, -239, 73], [877, -47, -291, 48], [951, 323, 0, 78], [895, 293, -27, 91]]

if __name__=='__main__':
    cert=audit(POINTS)
    assert cert['min_determinant']>0 and cert['feasible_count']==0,cert
    assert sorted(p for G in GROUPS for p in G)==list(range(40))
    col=[0]*24+[1]*6+[2]*5+[3]*5
    assert all(len(G)==5 and sum(col[p]==0 for p in G)==3 and len(set(col[p] for p in G))==3 for G in GROUPS)
    margin=min(dot(SCORES[i],POINTS[p]+(1000,))-dot(SCORES[j],POINTS[p]+(1000,)) for i,G in enumerate(GROUPS) for p in G for j in range(8) if j!=i)
    assert margin>0
    print(cert)
    print("All 8 groups are strictly realized by one power diagram; integer score margin",margin)
