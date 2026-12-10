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

macro=((7, 8, 9, 12, 18, 21, 24, 29, 30, 31), (4, 5, 6, 10, 11, 19, 20, 22, 23, 27, 28, 32, 33, 35, 36), (0, 1, 2, 3, 13, 14, 15, 16, 17, 25, 26, 34, 37, 38, 39))
G=[(7, 8, 9, 29, 30), (12, 18, 21, 24, 31), (4, 5, 11, 27, 33), (6, 10, 23, 32, 36), (19, 20, 22, 28, 35), (0, 1, 14, 34, 39), (2, 3, 17, 26, 37), (13, 15, 16, 25, 38)]
macro_scores=[[-100000000, -91038796, -100000000, -100000000], [-90333830, -95471238, -79876079, 100000000], [-89404174, -100000000, -80167894, 97699655]]
local_scores=[[[-100000000, -98754346, -93759083, -100000000], [-74501694, -100000000, -100000000, 100000000]], [[-92658982, -100000000, -30828383, 100000000], [-100000000, -82132951, -30966876, -100000000], [-74584037, -96872125, -100000000, 9442849]], [[-100000000, -90472257, -100000000, -100000000], [-26803745, -91680793, 100000000, 10055949], [-4583628, -100000000, 45139669, 16915044]]]

def winners(P,F):
    vx = [dot(f,P) for f in F]
    w=max(vx)
    return tuple(i for i,v in enumerate(vx) if v==w)
covered=set()
newrows={}
base=0
for j,R in enumerate(macro):
    q=len(R)//5
    rr=G[base:base+q]
    assert set().union(*(set(row) for row in rr))==set(R)
    for i,group in enumerate(rr):
        assert len(group)==5 and not covered.intersection(group)
        assert sorted(spec[p][0] for p in group)[:3]==['A']*3
        assert len(set(spec[p][0] for p in group))==3
        covered.update(group)
        for p in group:
            assert winners(X[p],macro_scores)==(j,)
            assert winners(X[p],local_scores[j])==(i,)
            if p<24: newrows[p]=base+i
    base+=q
assert len(covered)==40
E=[{newrows[p]+8 for p in range(3*i,3*i+3)} for i in range(8)]
E += [{i for i in range(8) if 8+j in E[i]} for j in range(8)]
reach={0}
while True:
    reach1=reach.union(*(E[i] for i in reach))
    if reach1==reach:break
    reach=reach1
assert len(reach)==16
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in M[1:]]) for j,x in enumerate(M[0]) if x)
assert all(det([list(f[:3])+[1] for f in S]) for S in combinations(fs,4))
assert all(det([list(f)+[1] for f in S]) for S in combinations(fs,5))
print('Integer-verified old bad diagram, generic lifting, explicit clean 2+3+3 chart, and connected majority incidence.')

assert all(det(list(S)) for S in combinations(X,4))
print("All four-point determinants of the base input are nonzero.")
