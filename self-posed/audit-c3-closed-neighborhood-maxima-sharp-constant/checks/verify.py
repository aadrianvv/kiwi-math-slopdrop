"""Exact replay, no numerical optimization, Python 3 standard library.
Optional system libgmp via ctypes speeds up what is otherwise native integer multiplication.
"""
import ctypes, ctypes.util, json, math, sys
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement

Q=F(9,16)+(F(2,504)-F(1,4004))/4
DATA=json.loads((Path(__file__).parent/'data.json').read_text())
T=[F(43658,10**5),F(49631,10**5),F(58619,10**5),F(65078,10**5),F(2,5),F(1,5),F(2,25)]
def low_risk(l,d,t):
    return sum((-1)**i*math.comb(l,i)*t**(d+i+1)/(d+i+1) for i in range(l+1))
def h(d):
    return max(low_risk(l,d,t) for l,t in enumerate(T))
POT={}
vals=iter(DATA['low_to_high_potentials_numerator'])
assert DATA['potential_denominator']==10**12
for d in range(2,40):
    for e in range(d+1,40):
        POT[d,e]=F(next(vals),10**12)
assert next(vals,None) is None
@lru_cache(None)
def cost(d,e):
    if e==40:return -h(d)
    if e==41:return min(cost(d,k) for k in range(11,40))
    if e==d:return F(0)
    return POT[d,e] if d<e else -POT[e,d]

# All d>=40: per-adjacent-center charge bounded by h(e); h(d)<= (2/3)^(d+1)/(d+1).
for l,t in enumerate(T):
    assert 0<t<F(2,3)
    assert l*F(1,2)+F(l,l+1)+(1-t)**(l+1)/(l+1)+F(2,3)**41 < Q*(l+1)
assert Q>F(1,2) and 1+F(2,3)**41 < Q*8-F(7,2)

# Low degrees: type 41 stands for all 11..39, envelope degree 11 and
# charge no larger than any actual degree in that group. Type 40 covers all d>=40.
CAT=[*range(2,11),40,41]
@lru_cache(None)
def signed_poly(ds):
    if not ds:return (1,)
    p=signed_poly(ds[:-1]); d=ds[-1]
    out=list(p)+[0]*d
    for i,c in enumerate(p):out[i+d]-=c
    return tuple(out)
MUL=math.lcm(*range(1,330))
@lru_cache(None)
def weight(l,n):
    s=sum((-1)**j*math.comb(l,j)*(MUL//(n+j+1)) for j in range(l+1))
    assert n+l+1<330
    return s
low_count=0; tight=[]
for d in range(2,9):
    for l in range(d):
        target=Q*(l+1)
        for types in combinations_with_replacement(CAT,d-l):
            ds=tuple(sorted(11 if x==41 else x for x in types))
            p=signed_poly(ds)
            if l:
                val=F(l,2)+1-F(sum(a*weight(l,i) for i,a in enumerate(p)),MUL)
            else:
                p2=signed_poly(tuple(e-1 for e in ds))
                val=1+F(sum(a*weight(0,i+d) for i,a in enumerate(p2))-sum(a*weight(0,i) for i,a in enumerate(p)),MUL)
            budget=target+sum(cost(d,e) for e in types)
            assert val<=budget,(d,l,types,val-budget)
            if val==budget:tight.append((d,l,types))
            low_count+=1
assert tight==[(5,3,(5,5))]
print("Low exact local types:",low_count,"unique equality type:",tight,flush=True)

# Medium degrees: exact lower/upper moments from binned integer convolution.
S=1<<384
WIDTH=80
N=256
CUTOFF=40

def maybe_gmp():
    try:
        cap=ctypes.util.find_library("gmp")
        if not cap:return None
        lib=ctypes.CDLL(cap)
        class Z(ctypes.Structure):
            _fields_=[("alloc",ctypes.c_int),("size",ctypes.c_int),("limb",ctypes.c_void_p)]
        fn={}
        for name,args in [
                ('init',[ctypes.POINTER(Z)]),('clear',[ctypes.POINTER(Z)]),
                ('import',[ctypes.POINTER(Z),ctypes.c_size_t,ctypes.c_int,ctypes.c_size_t,ctypes.c_int,ctypes.c_size_t,ctypes.c_void_p]),
                ('export',[ctypes.c_void_p,ctypes.POINTER(ctypes.c_size_t),ctypes.c_int,ctypes.c_size_t,ctypes.c_int,ctypes.c_size_t,ctypes.POINTER(Z)]),
                ('mul',[ctypes.POINTER(Z),ctypes.POINTER(Z),ctypes.POINTER(Z)])]:
            f=getattr(lib,'__gmpz_'+name); f.argtypes=args; fn[name]=f
        fn['export'].restype=ctypes.c_void_p
        for name in ('init','clear','import','mul'):fn[name].restype=None
        def mul(a,b):
            x,y,z=Z(),Z(),Z()
            for v in (x,y,z):fn['init'](ctypes.byref(v))
            for v,raw in ((x,a),(y,b)):fn['import'](ctypes.byref(v),len(raw),-1,1,0,0,raw)
            fn['mul'](ctypes.byref(z),ctypes.byref(x),ctypes.byref(y))
            out=ctypes.create_string_buffer(len(a)+len(b)); used=ctypes.c_size_t()
            fn['export'](out,ctypes.byref(used),-1,1,0,0,ctypes.byref(z))
            for v in (x,y,z):fn['clear'](ctypes.byref(v))
            return out.raw
        assert int.from_bytes(mul(b'\x11',b'\x12'),'little')==306
        return mul
    except (OSError,AttributeError):
        return None

mul=maybe_gmp()
if mul is None:
    def mul(a,b):
        return (int.from_bytes(a,'little')*int.from_bytes(b,'little')).to_bytes(len(a)+len(b),'little')

@lru_cache(maxsize=3)
def betapack(d):
    # Beta(n+1,d+1)=1/((n+d+1)*comb(n+d,d)).
    # Extra slots accommodate the degree of the reference polynomial.
    return b''.join((S//((i+d+1)*math.comb(i+d,d))).to_bytes(WIDTH,'little')
                    for i in range(N*CUTOFF+40*40+1))

def moments(d,poly):
    # all coefficients nonnegative; beta rounding errors are <1 in fixed scale
    length=len(poly)-1
    assert (S*sum(poly)).bit_length()<WIDTH*8
    first=b''.join(a.to_bytes(WIDTH,'little') for a in reversed(poly))
    out=mul(first,betapack(d))
    return [int.from_bytes(out[WIDTH*(length+n):WIDTH*(length+n+1)],'little')
            for n in range(N*CUTOFF+1)]

def geom_multiply(poly,e):
    out=[]
    rolling=0
    for i in range(len(poly)+e-1):
        if i<len(poly):rolling+=poly[i]
        if 0<=i-e<len(poly):rolling-=poly[i-e]
        out.append(rolling)
    return out

def floorfrac(x):
    return x.numerator//x.denominator
def ceilfrac(x):
    return -floorfrac(-x)
def ceild(n,d):
    return (n+d-1)//d

medium_seen=set()
smallest=None
for d,l,star in DATA['medium_reference_stars']:
    assert 9<=d<40 and 0<=l<d and (d,l) not in medium_seen
    medium_seen.add((d,l))
    assert all(2<=e<=40 and isinstance(a,int) and a>0 for e,a in star)
    assert len({e for e,a in star})==len(star)
    m=d-l
    assert sum(a for e,a in star)==m
    poly=[1]
    for e,a in star:
        for i in range(a):poly=geom_multiply(poly,e)
    # Leafless envelope: 1-(1-x^d)*product(1-x^neighbor).
    D=d if l else d+1
    if not l:poly=geom_multiply(poly,d)
    C=sum(poly)
    moms=moments(D,poly)
    lo={e:sum(moms[e*k]//k for k in range(1,N+1)) for e in range(2,41)}
    g=S*C*math.factorial(D)
    hi={e:lo[e]+N*(C+1)+ceild(g,(D+1)*(e*N)**(D+1)) for e in lo}
    upper=ceilfrac(S*(F(l,2)+1))-moms[0]-sum(a*lo[e] for e,a in star)
    upper+=m*max(hi[e]-floorfrac(S*cost(d,e)) for e in lo)
    margin=floorfrac(S*Q*(l+1))-upper
    assert margin>0,(d,l,margin/S)
    if smallest is None or margin<smallest[0]:smallest=(margin,d,l)
assert medium_seen=={(d,l) for d in range(9,40) for l in range(d)}
print("Medium exact tangent types:",len(medium_seen),"minimum certified margin >",
      smallest[0]*10**7//S, "/ 10^7 at",smallest[1:],flush=True)
print("Sharp value:",Q,flush=True)
