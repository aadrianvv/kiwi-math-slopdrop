"""Exact instance: no all-cross coarsening works, but one cross cell can be a bridge."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache

def dot(p,q): return sum(x*y for x,y in zip(p,q))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def plane(a,b,c):
    return tuple((-1)**j*dot(tuple(a[k] for k in range(4) if k!=j),
        cross(tuple(b[k] for k in range(4) if k!=j),tuple(c[k] for k in range(4) if k!=j))) for j in range(4))
spec=[]
def record(color,*restr):
    assert sum(w for j,w in restr)==1
    spec.append((color,restr))
for i in range(8):
    for k in range(3):record('A',(i,F(1)))
record('B',(0,F(1,2)),(4,F(1,2))) # Hall point
record('B',(0,F(1,10)),(4,F(1,10)),(1,F(4,5)))
path=[5,7,6,2,3]
for k,(a,b) in enumerate(zip(path,path[1:])):
    record('B',(a,F(4-k,5)),(b,F(k+1,5)))
for col,path in [('C',[0,2,3,1,4]),('D',[6,7,5,4,0])]:
    record(col,(path[0],F(1)))
    for k,(a,b) in enumerate(zip(path,path[1:])):
        record(col,(a,F(k+1,5)),(b,F(4-k,5)))

X = [(-191705840118, -861142634455, 54821087208, 15046490862), (-245059286409, -5331024116635, -636981679146, 107065572033), (-11799720347676, -13995654759983, 4134447371808, 232971622728), (-45090421047, -158001064500, 123141019750, 3277396500), (-1418929898624, -323173187680, 2069392918655, 31385636240), (-107982525084, -25238962450, 16581993375, 4342066050), (-2467752463395, 1769968397340, 1011388859364, 189876427780), (-18461414798640, 9299378669162, -29028925838835, 413468271180), (-4009174034460, 9753877137411, -7682215241536, 221443474776), (-26346986219379, 21213538049408, 13495191133248, 385225692864), (-52198720780175, 39593258454200, 48372824034812, 674714169725), (-363884392797, 733668304832, 476610929652, 113229300612), (1256499217116, -528919395795, -2265005535104, 13833678651), (1119071970792, -475784609344, -770698216233, 22073033664), (58239434807400, -22688671430359, -40531227932706, 773518651059), (580444512865, -1883430767964, 83431495156, 27998634156), (2993221648976, -16024669699995, 638327226240, 233099428320), (14938852917599, -4928315555560, 21337127586630, 246371714636), (19208913955, 2189785582710, -423106569333, 34301971935), (2943647361629, 1741121934168, 298051314420, 72802425580), (12116137255568, 2434606370085, -546653044800, 190224927660), (-1090593754452, 28645715954570, -524358291600, 602184771045), (4018102281816, 2085573081092, 739026956759, 184681116326), (1640371971518, 1505386980097, 3042330481866, 55253746149), (-15226407970562528681, -45952380729477553442, -101552224989935681295, 8910837907645234176), (-1025956427871639415793029, -2358500834158738009855735, -661307514111757350465341, 1858212472335773710311870), (551916375470152357, -74986943968938579, 1264036333707923488, 184391386673735907), (150387897770014918733, 55025242831822002515, 32287823708850942041, 22394940237237396540), (-5634073103577346024, 7842795658158828693, -25821946346081151105, 11258753804386005016), (-46137407831728370581, 2613840241271442983, 13706298586233333626, 412150305434790825), (-1485638405050, -1363447903884, -830464310220, 20176344975), (-72942005355785645, -46662710148312354, -119958210129388208, 10531228082172000), (-2320211623076619077444, -103415779193946472745, 622074321428092073086, 47302712574310881090), (-11597949523556003906, -351563016764548865, 13276114012406602763, 763759039475891200), (-44795836979325697360, -39452971611464439190, -29762506493814161639, 58041847094522070780), (350846329770, 93911834552, -189419446971, 4188302802), (140190540371077486224, 1067610434627024098690, -31512423268731159347, 58578143703411508110), (1174768183729081572899, 188230428401697552858, 470700171131257492229, 40757707194737933700), (30622454968741289217, -55990248198094622894, -20133900183441635787, 9644755533847610028), (702104692505066169433, -4145567277708326496170, -2382196190883544738025, 117015523012583580000)]
fs = [(-11067, -13722, -3508, -10760), (-9777, -9433, 10477, 373), (-16807, 8580, -8184, -4962), (-11904, 4162, 9028, -481), (10148, -6956, -8113, 7902), (14417, -9878, 5550, 5907), (12841, 11103, -10129, 3656), (9064, 12700, 10837, -5132)]

mass={c:[F(0)]*8 for c in 'ABCD'}
tie=[]
for p,(col,S) in zip(X,spec):
    vv=[dot(f,p) for f in fs]
    assert set(i for i,v in enumerate(vv) if v==max(vv))==set(j for j,t in S)
    for j,w in S:mass[col][j]+=w
    i=S[0][0]
    for j,w in S[1:]:
        rr=[0]*32;rr[4*i:4*i+4]=p;rr[4*j:4*j+4]=[-u for u in p];tie.append(rr)
for i in range(8):
    assert mass['A'][i]==3 and sum(mass[c][i] for c in 'BCD')==2
    assert max(0,mass['B'][i]-1)-(max(0,mass['C'][i]-1)+max(0,mass['D'][i]-1))/2==-F(1,10)
assert [sum(mass[c]) for c in 'ABCD']==[24,6,5,5]
def modular_rank(A,p=1000003):
    piv={}
    for row in A:
        a=[x%p for x in row]
        for j in range(len(a)):
            if not a[j]:continue
            if j in piv:
                k=a[j];a=[(x-k*y)%p for x,y in zip(a,piv[j])]
            else:
                z=pow(a[j],-1,p);piv[j]=[x*z%p for x in a];break
    return len(piv)
assert len(tie)==15 and modular_rank(tie)==15
P=[r for r,(col,S) in enumerate(spec) if col in 'CD' or r==24]
assert len(P)==11 and sum(min(2,len({spec[r][0] for r in P if i in {j for j,_ in spec[r][1]}})) for i in range(8))==10
rows=[sum(1<<p for p,(_,S) in enumerate(spec) if any(j==i for j,t in S)) for i in range(8)]
masks=[]
for i,j,k in combinations(range(40),3):
    q=plane(X[i],X[j],X[k]); plus=minus=0
    for p,x in enumerate(X):
        d=dot(q,x)
        if d>0:plus|=1<<p
        if d<0:minus|=1<<p
    assert (plus|minus).bit_count()==37
    masks.append((plus,minus))
plane_universe=(1<<len(masks))-1
def allowed(p,i):
    v=bytearray((len(masks)+7)//8)
    for k,m in enumerate(masks):
        if not (m[i]>>p)&1:
            v[k>>3]|=1<<(k&7)
    return int.from_bytes(v,'little')
prec=[(allowed(p,0),allowed(p,1)) for p in range(40)]
@lru_cache(None)
def intersections(A):
    if not A:return (plane_universe,plane_universe)
    x=A&-A
    a,b=intersections(A-x)
    u,v=prec[x.bit_length()-1]
    return a&u,b&v
def sep(A,B):
    a,b=intersections(A)
    c,d=intersections(B)
    return bool((a&d)|(b&c))
ALL=(1<<40)-1
Amask=(1<<24)-1
from collections import Counter
masks_bcd=(63<<24,31<<30,31<<35)
def splits(S):
    if not S:
        yield ()
        return
    a,*T=S
    for bit in range(1<<len(T)):
        I=(a,)+tuple(x for j,x in enumerate(T) if bit>>j&1)
        for out in splits(tuple(x for j,x in enumerate(T) if not bit>>j&1)):
            yield (I,)+out
@lru_cache(None)
def union(I):
    M=0
    for i in I:M|=rows[i]
    return M
@lru_cache(None)
def possible(I):
    M=union(I)
    A=M&Amask
    cand=M&~Amask
    force=cand&~union(tuple(i for i in range(8) if i not in I))
    choose=[p for p in range(24,40) if ((cand&~force)>>p)&1]
    q=len(I)
    return tuple(A|m for sub in combinations(choose,2*q-force.bit_count()) 
                 if all((z&(m:=force|sum(1<<i for i in sub))).bit_count()<=q for z in masks_bcd)) if force.bit_count()<=2*q else ()
def investigate(G):
    options=sorted((possible(I) for I in G),key=len)
    count=good=0
    example=None
    def rec(k,left,queue,clean):
        nonlocal count,good,example
        if k==len(options):
            assert left==ALL
            count+=1
            if clean:
                good+=1
                example=queue
            return
        for z in options[k]:
            if z&left:continue
            pp=clean and all(sep(min(z,p),max(z,p)) for p in queue)
            rec(k+1,left|z,queue+(z,),pp)
    rec(0,0,(),True)
    return count,good,example
print('Exact bad zero verified. Auditing every proper partition of its eight cells.')
stats={}
for G in splits(tuple(range(8))):
    if len(G)==1:continue
    a,b,w=investigate(G)
    key=len(G),sum(len(I)>1 for I in G)
    c=stats.setdefault(key,Counter())
    c.update(cell_partitions=1,assignments=a,separated=b)
    if w and len(G)==6 and key[1]==2 and c['separated']==b: print('Joint two-pair certificate (masks)',G,w)
for k,c in sorted(stats.items()):print(k,dict(c))
print('total',sum(c['cell_partitions'] for c in stats.values()),sum(c['assignments'] for c in stats.values()),sum(c['separated'] for c in stats.values()))
assert sum(c['cell_partitions'] for c in stats.values())==4139

macro=((7,8,9,12,18,21,24,29,30,31),(4,5,6,10,11,19,20,22,23,27,28,32,33,35,36),(0,1,2,3,13,14,15,16,17,25,26,34,37,38,39))
regions=[sum(1<<p for p in row) for row in macro]
assert sum(regions)==ALL and all(not a&b and sep(a,b) for a,b in combinations(regions,2))
for q,M in zip((2,3,3),regions):
    assert (M&Amask).bit_count()==3*q and M.bit_count()==5*q and all((M&z).bit_count()<=q for z in masks_bcd)
assert sum(c['separated'] for c in stats.values())==155
assert all(c['separated']==0 for (regions,k),c in stats.items() if k<=1)
assert stats[(6,2)]['separated']==18
print('Independent valid 2+3+3 split verified by integer determinants.')

# Independent full eight-group refinement of two simultaneous opposite-pair pools.
coarse=[17213423672,274945245184,34495791104,550829555719,215299919360,6727692736]
assert sum(coarse)==ALL and all(not a&b and sep(a,b) for a,b in combinations(coarse,2))
sizes=[M.bit_count()//5 for M in coarse]
assert sorted(sizes)==[1,1,1,1,2,2]
def valid(M,q):
    return M.bit_count()==5*q and (M&Amask).bit_count()==3*q and all((M&z).bit_count()<=q for z in masks_bcd)
out=[]
for M,q in zip(coarse,sizes):
    assert valid(M,q)
    inds=[p for p in range(40) if (M>>p)&1]
    if q==1:
        out.append(M)
        continue
    for inds1 in combinations(inds,5):
        S=sum(1<<p for p in inds1);T=M^S
        if valid(S,1) and valid(T,1) and sep(S,T):
            out.extend((S,T));break
    else:
        raise AssertionError('No valid refinement')
assert len(out)==8 and sum(out)==ALL and all(not a&b and sep(a,b) for a,b in combinations(out,2))
print('Eight exact final groups:',[[p for p in range(40) if (M>>p)&1] for M in out])

# The same power-cell geometry and eligibility obstruction persist on an open interval.
def vary(t):
    u,v=(1-t)/(2+t),t/(2+t)
    assert 0<u<F(1,4) and 0<v<F(1,4)
    V=[4*v-u,1-u,1-u,1-u,4*u-v,1-v,1-v,1-v]
    target=[[(3,V[j],1+u if j<4 else 1-4*u if j==4 else 0,
             1+v if j>=4 else 1-4*v if j==0 else 0) for j in range(8)]][0]
    varied=spec[:24]+[spec[24]]
    varied.append(('B',((0,V[0]-F(1,2)),(4,V[4]-F(1,2)),(1,V[1]))))
    bp=[5,7,6,2,3]
    for k,(a,b) in enumerate(zip(bp,bp[1:])):
        w=sum(V[j] for j in bp[:k+1])-k
        varied.append(('B',((a,w),(b,1-w))))
    for col,route,x in [('C',[0,2,3,1,4],u),('D',[6,7,5,4,0],v)]:
        varied.append((col,((route[0],F(1)),)))
        for k,(a,b) in enumerate(zip(route,route[1:]),1):
            varied.append((col,((a,k*x),(b,1-k*x))))
    sums={c:[F(0)]*8 for c in 'ABCD'}
    for (col,S),(oc,os) in zip(varied,spec):
        assert col==oc and {i for i,w in S}=={i for i,w in os} and sum(w for i,w in S)==1 and all(w>0 for i,w in S)
        for i,w in S:sums[col][i]+=w
    assert list(zip(*(sums[c] for c in 'ABCD')))==target
    for i in range(8):
        A,B,C,D=target[i]
        assert B+C+D==2 and max(0,B-1)-t*max(0,C-1)-(1-t)*max(0,D-1)==-t*u
for t in (F(9,20),F(49,100),F(1,2),F(51,100),F(27,50)):
    vary(t)
print('Same geometry and Hall/one-pool obstructions verified for five interior weights from the open interval (4/9,6/11).')
