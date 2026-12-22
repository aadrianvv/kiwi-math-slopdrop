# disconnected h_r(sigma) by type; recursion via J_d: class-function based: compute via f_{d}(sigma) recursion on types
import sys,time
from flint import fmpz_poly
from comp import parts,srt
D=int(sys.argv[1]) if len(sys.argv)>2 else 3; RM=int(sys.argv[2]) if len(sys.argv)>2 else 4
t=fmpz_poly([0,1])
# F[d][r][mu]; h_r(rho), rho in S_d with d in a cycle of length m1 (choose), 
# U_r(rho)= words with >=1 factor of d: U_r = sum_a (h_{r-1}+ (1/t) stuff) -> define V_r = coefficient of sum_{m>=1} Q_{d-1} z^m J^m
# V_r(rho)=sum_a [V_{r-1}(rho(a d)) + Q'_{r-1}(rho(a d))], Q' = Q_{d-1} supported on perms fixing d ; h_r = tV_r + Q'_r
# V not class function: depends on (length of cycle of d, rest)
F={(0,):None}
prev={r:{():fmpz_poly([1 if r==0 else 0])} for r in range(RM+1)}
ALL={0:prev}
for d in range(1,D+1):
    keys=[(m,p) for m in range(1,d+1) for p in parts(d-m)]
    V=[{k:fmpz_poly([]) for k in keys}]
    for r in range(1,RM+1):
        def val(m,p):
            v=V[r-1][m,p]
            if m==1: v=v+ALL[d-1][r-1][p]
            return v
        N={}
        for (m,p) in keys:
            s=fmpz_poly([])
            for i in range(len(p)):
                if i and p[i]==p[i-1]: continue
                s+=p[i]*p.count(p[i])*val(m+p[i],p[:i]+p[i+1:])
            for a in range(1,m): s+=val(a,srt(p+(m-a,)))
            N[m,p]=s
        V.append(N)
    ALL[d]={}
    for r in range(RM+1):
        ALL[d][r]={}
        for mu in parts(d):
            m,p=mu[-1],mu[:-1]
            v=t*V[r][m,p]
            if m==1: v=v+ALL[d-1][r][p]
            ALL[d][r][mu]=v
def nreal(P):
    # number of real roots of squarefree part, returns True if all real
    if P.degree()<2: return True
    P0=P; P1=P.derivative()
    # sturm
    seq=[P0,P1]
    while True:
        a,b=seq[-2],seq[-1]
        if b.degree()<=0: break
        c=b[b.degree()]; k=a.degree()-b.degree()+1
        m=c**k; 
        q,rr=divmod(m*a,b)
        if rr==0: break
        rr=-rr if m>0 else rr
        g=rr.content(); seq.append(fmpz_poly([x//g for x in rr.coeffs()]))
    def var(sg):
        s=0;l=0
        for p in seq:
            v=p[p.degree()]*(sg**p.degree())
            if l and v*l<0: s+=1
            l=v
        return s
    n=var(-1)-var(1)
    g=seq[-1]
    dist=P.degree()-(g.degree() if len(seq)>1 else 0)
    return n==dist
if __name__=="__main__":
    print(ALL[3][2],ALL[3][4])
    for d in range(2,D+1):
        tot=bad=0;ex=None
        for r in range(RM+1):
            for mu,P in ALL[d][r].items():
                if P==0: continue
                tot+=1
                if not nreal(P): bad+=1; ex=ex or (r,mu,P)
        print(d,tot,bad,ex)
