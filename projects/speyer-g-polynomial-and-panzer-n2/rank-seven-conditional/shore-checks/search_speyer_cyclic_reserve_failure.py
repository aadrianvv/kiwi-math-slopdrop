from functools import lru_cache
from random import Random
from verify_speyer_cyclic_free_coextension import *
@lru_cache(None)
def A(R):
    E=len(R)-1
    r=R[E]
    out=[0]*(min(r,E.bit_count()-r)+1)
    for Y in range(len(R)):
        if R[Y]!=r or any(R[Y^q]!=r for q in bits(Y)):continue
        for i,k in enumerate(lminus(restrict(R,Y))):out[i]+=(-1)**(Y.bit_count()-r)*k
    return tuple(out)
def cols(V):
    R=[0]*(1<<len(V))
    spans=[{0} for _ in R]
    for s in range(1,len(R)):
        p=s&-s;v=V[p.bit_length()-1];sp=spans[s^p]
        if v in sp:spans[s]=sp;R[s]=R[s^p]
        else:spans[s]=sp|{x^v for x in sp};R[s]=R[s^p]+1
    return tuple(R)
def check(R,targets=(3,),allmarks=True,each=False):
    E=len(R)-1; rank=R[E]
    if any(R[p]==0 or R[E^p]<rank for p in bits(E)):return
    if len(components(E,R.__getitem__))!=1:return
    proper=[F for F in range(1,E) if all(R[F^p]==R[F] for p in bits(F)) and all(R[F|p]>R[F] for p in bits(E^F))]
    terms={F:A(restrict(R,F)) for F in proper}
    out={i:[] for i in targets}
    for p in (list(bits(E)) if allmarks else [1]):
        reserve=g(cofree(contract(R,p)))
        neg={i:0 for i in targets};pos=neg.copy()
        for F in proper:
            if F&p:continue
            co=g(cofree(contract(R,F|p)))
            z=polys(terms[F],co)
            for i in targets:
                if i<len(z):
                    (neg if z[i]<0 else pos)[i]+=z[i]
        for i in targets:
            out[i].append(((reserve[i] if i<len(reserve) else 0)+neg[i],pos[i]))
    if each:print('rank',rank,'size',E.bit_count(),'g',g(R),'mins',[min(t) for t in out.values()],'maxs',[max(t) for t in out.values()],flush=True)
    return out
if __name__=='__main__':
    dense=[list(range(1,8)),list(range(8,16)),list(range(1,16)),list(range(16,32)),list(range(1,16))+[16,17]]
    for V in dense:
        D=cols(V)
        print(V,flush=True)
        for N in [D,dual(D)]:
            if len(V)>16:continue
            check(N,range(1,min(N[-1],len(V)-N[-1])+1),False,True)
    rng=Random(888)
    for n in range(7,15):
        for itr in range(120):
            r=rng.randrange(max(3,n.bit_length()),min(n-2,7)+1)
            V=rng.sample(range(1,1<<r),n)
            R=cols(V)
            o=check(R,(3,))
            if o and max(x[0] for x in o[3])<0:
                od=check(dual(R),(3,))
                print('obstruction',V,o,od,flush=True)
                if od and max(x[0] for x in od[3])<0:quit()
        print('tested size',n,flush=True)
