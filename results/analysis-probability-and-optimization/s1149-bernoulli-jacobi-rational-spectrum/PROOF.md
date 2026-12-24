# Exact rational-eigenvalue probability for the Bernoulli Jacobi path

Research draft with internal proof and exact arithmetic checks. Let H_n be the real symmetric n×n tridiagonal matrix with ones immediately above/below the diagonal and independent diagonal entries V_i∈{0,1}, with q=Pr(V_i=0)∈(0,1), p=1−q. There are explicit R(q)>1 and C(q)>0 such that
   Pr(0∈spec H_n) ∼ C(q) n^(−3/2) R(q)^(−n),
   Pr(1∈spec H_n) ∼ C(p) n^(−3/2) R(p)^(−n);
and the probability H_n has **some rational eigenvalue** is asymptotic to the sum of those two formulas. For the fair law, R⁻¹≈0.985740097399213 and C≈160.3744 (slow asymptotic). This is an exact rational-root event, not an asymptotic for every reducible characteristic polynomial and not the A_n versus S_n discriminant question. For the fair law this gives an exponential lower bound on reducibility with a larger base than the all-equal or palindrome witnesses. Bary-Soroker–Garzoni–Sodin arXiv:2502.17218 transfer recurrence is standard and their Theorem 1 explicitly gives an all-equal lower witness; their ERH-based irreducibility scope and the separate recent CT consequence are separate from the calculation here. Targeted searches for Bernoulli Jacobi fixed-energy atoms, modular free-product exact return rates, and the numerical constant found no identical result; standard transfer and free-product machinery is credited, and priority remains provisional.

For prior free-product nearest-neighbor and modular-group traffic equations see [Mairesse–Mathéus, §§4.1–4.2](https://arxiv.org/abs/math/0509211). We use that classical setting and do not claim a new point-return exponent for the group. The result here concerns the Jacobi parabolic coset, the lag of the outer rational energies, and the joint-root estimate.

## 1. Energy zero as a free-product coset

Use T(λ)=[[λ,−1],[1,0]], s=T(0), r=T(−1), in Γ=PSL₂(Z)=⟨s,r:s²=r³=1⟩=C₂*C₃. This is the classical modular-group presentation, since rs is translation by −1 and r is conjugate to the inverse of the usual order-three generator. The transfer recurrence for P_n(λ)=det(λI−H_n) has P_0=1,P_−1=0 and applies T(λ−V_i) to (P_(i−1),P_(i−2)); reversal of product order does not change the iid law. Thus at 0 the walk uses s,r with weights x=qz,y=pz in a generating series counted by n. It is an eigenvalue iff its transfer sends ∞ to 0, i.e. product lies in s⟨rs⟩, since the stabilizer of ∞ is exactly the translations.

The right Cayley graph is a tree of triangular r-blocks and s-edges, glued at vertices (the normal form in the free product). Let S,A,B be first-hitting series from e to s,r,r² respectively. To get from e to s after an initial r one must first return e; the first-hit series from r to e is B by left translation. To get to r after an initial s requires analogous return S. To reach r² one must pass r (the triangle's permitted orientation is e→r→r²→e; excursions into attached branches return to their starting vertex). Consequently
   S=x/(1−y B),       A=y/(1−x S),       B=A²,
   G=1/(1−x S−y B) (Green return series at e).
For any reduced syllable word, its Green function is G times the product of first-hit series for its syllables: intermediate changes of factor occur at mandatory cut vertices, and the strong Markov decomposition applies. The coset s⟨rs⟩ has reduced sequences s(rs)^m (m≥0), and r²(sr²)^(j−1) (j≥1). Hence the exact energy-zero generating function is
   H₀(z) = G [S/(1−SA) + B/(1−SB)].
This vertex event includes precisely the desired eigenvalue test, not a return-to-identity surrogate.

## 2. Radius, uniqueness and positive constant

Put t=xS, u=yB. Then t=x²/(1−u), u=y³/(1−t)². With x=qz,y=pz define
   F(t,z)=t[1−(pz)³/(1−t)²]−(qz)².
The branch with t(0)=0 has nonnegative coefficients by fixed-point recursion t=x²+tu, u=y³/(1−t)². For positive z with pz<1, F is strictly concave in 0<t<1, negative at t=0 and tends to minus infinity at t=1. It is positive somewhere for z small and its maximum decreases strictly with z, as F_z<0 for t>0. Its first merging of the two positive roots is at F=F_t=0, with 0<t,u<1. The unique solution follows also from the critical identity t+u+tu=1, equivalent to Jacobian product 1, and
   (1+t)(1−t)^6 = 8(p/q)^6 t^6,
   R(q)=√2 t / (q√(1+t)).
The ratio (1+t)(1−t)^6/t^6 strictly decreases on (0,1) from infinity to zero. At z=1, t=q,u=p is a root with F_t=−q<0, so a smaller positive root is stable and has F>0 somewhere between the roots. Thus R(q)>1. Up to R(q), fixed-point iteration is bounded by the positive smaller solution, proves radius at least R and identifies the branch. Both F_z,F_tt are strictly negative at criticality, so implicit inversion (or Taylor expansion solving z as analytic function of t) gives
   t=t_c−η√(1−z/R)+O(1−z/R),   η=√(2R F_z/F_tt)>0.
In particular the radius is R. At criticality S²=t/(1−u)=1/(1+u)<1, A³=u/(1−t)=1/(1+t)<1 and 1−t−u=tu>0. Thus none of the Green or coset denominators becomes singular first, for any bias.

The support of t includes degrees 2,5,7, hence |t(Re^{iθ})|<t(R) for θ≠0 mod 2π by strict triangle inequality. Boundary evaluations converge absolutely from positivity and boundedness. The u inequality is at least weak and the modulus of the fixed-point Jacobian product is strictly less than its value 1 at R (use the t strictness in 1−t factors, or derivative of F). Hence all other boundary points are regular; the remaining denominators are bounded there by the same real estimates. This algebraic series has a slit neighborhood at its sole dominant square-root singularity. Write Φ(t,z) for the H₀ formula with S=t/(qz), A=pz/(1−t), B=A², u=pz·B, G=(1−t−u)^(−1). At (t_c,R), Φ_t>0 (each expression increases with t at fixed z), so the coefficient transfer gives C(q)=ηΦ_t(t_c,R)/(2√π)>0 in the stated asymptotic. The first 18 exact fair binary word counts are
   1,1,2,5,6,17,25,53,102,178,378,658,1335,2503,4753,9362,17430,34372.
They match coefficient expansion with x=y=z when counting words. The proof does not depend on these counts.

## 3. Other integer energies and strict lag of −1,2

Jacobi eigenvalues lie strictly in (−2,3): the off-diagonal path matrix has spectrum in [−2 cos(π/(n+1)),2 cos(π/(n+1))], and the diagonal lies between 0 and I in Loewner order. A rational root of the monic integer characteristic polynomial is integer; the only possibilities are −1,0,1,2. Alternating signs on standard coordinates negate the off-diagonal, so D(I−H_n)D restores off-diagonal +1 and exchanges V with 1−V; it sends λ to 1−λ. Thus 1 and 2 have the 0 and −1 laws with q,p swapped.

At energy −1 the transfer letters are r and rsr. Conjugate by r to get r and r²s and target coset ⟨rs⟩r². Use a two-state automaton over the right Cayley graph: ready or pending. A ready r edge has weight x; begin the composite r²s with a ready→pending r² move of weight y; pending then must take s of weight 1 back to ready. Define first-hitting 2×2 matrices F_s,F_r,F_(r²), rows initial state, columns final state. A hit of s ends ready, a hit starting pending takes the single s edge immediately, so F_s=[[a,0],[1,0]]. Before a triangle move there can be an s-excursion with matrix K_s=[[0,0],[a,0]], hence effective r and r² moves have matrices x v e_readyᵀ and y v e_pendingᵀ with v=(1,a)ᵀ. The first hit of r is a direct r move or a first r² move then r² to target; reverse roles for r². Solving this pair yields
   F_r = v [x, y²a]/(1−xy a),     F_(r²) = v [x², y]/(1−xy a).
Indeed equations R=x v e₁ᵀ+y v e₂ᵀ B and B=y v e₂ᵀ+x v e₁ᵀ R give these rows. The r-block first-return matrix K_r has only top row, entries (x³+xy a,xy+y³ a²)/(1−xy a). Now F_s=(I−K_r)^(−1) [[0,0],[1,0]], which reduces to the scalar equation
   a=xy+x³ a+(2xy+y³)a².
The return resolvent (I−K_s−K_r)^(−1) has determinant denominator (1−(K_r)₁₁)(1−a²). Target reduced words are (rs)^m r² for m≥0 and (sr²)^(j−1) s r for j≥1. Their two sums converge whenever the rank-one matrices F_r F_s and F_s F_(r²) have eigenvalues
   a(x+y²)/(1−xy a) <1,       (y+a x²)/(1−xy a)<1.
Then the total ready-to-ready Green mass is finite (sum those prefix products times the return resolvent).

Evaluate these at z=R(q). With t=t_c, x=√2t/√(1+t), y=(1−t)/(1+t)^(1/3). The scalar equation has strict supersolution 2/3 because 17xy+6x³+4y³<6. An exact polynomial certificate appears below. Thus a≤2/3 by nonnegative-series iteration, 1−xy a>0, and 1−(K_r)₁₁>0 from the scalar equation. To bound coset radii note x≤t(1+(1−t)/2) by squaring, y≤1−t, so x+y≤9/8. The first radius is <1 because (2/3)(x+y²+xy)≤(2/3)(x+y+y/8)≤5/6. Also 1−y≥t+(1/5)t(1−t) by the chord bound (1+t)^(−1/3)≤1−t/5. For t≤1/2, a x(x+y)≤(2/3)√2(9/8)t<1.1t≤1−y; for t≥1/2 use √(2/(1+t))≤√(4/3), obtaining a x(x+y)<t≤1−y. These strict inequalities and the strict supersolution persist for some z>R(q), proving Pr(−1∈spec)=O(R_−^(−n)) for some R_−>R(q). Reflection gives the corresponding bound for energy 2 versus 1. (Fair-law −1 counting branch numerically z≈0.52020973 versus zero branch ≈0.50723309, not needed.)

## 4. The overlap of 0 and 1 is exponentially negligible

By reflecting V if needed, take q≥1/2 for this argument (thus we need negligible overlap compared with the s-majority energy-zero marginal, even without comparing R(q) and R(p)). In disjoint length-five blocks mark any of r s⁴, s² r s², s⁴ r in the energy-zero alphabet. They have the same energy-zero product r and iid marker probability m=3 q⁴p. Conditional on the marker pattern and all unmarked words, the energy-zero event is fixed. Each marked block remains independently uniform among its three words.

At energy one, conjugation by s sends T(1) to r^−1 (indeed T(1)=s r^−1 s), and T(0) remains s. Thus substitution s→r^−1,r→s sends the three marked words to s r², r s r, r² s. Conjugating the target has left a coset of a cyclic stabilizer. Relative left differences from s r² are X=r s r s r and Y=r s r² s; X is conjugate to the cyclically reduced s r s r² and Y is itself cyclically reduced, each infinite order. XY has reduced length 8 and YX length 9, so they do not commute. Their subgroup is virtually free (PSL₂(Z) has a free finite-index subgroup) and nonamenable: in a virtually cyclic subgroup here, two infinite-order elements would commute (alternatively use the action on the free-product tree: any virtually cyclic subgroup with infinite hyperbolic elements preserves their common axis, edge stabilizers trivial, so embeds in the infinite dihedral group). This last tree argument avoids any possible finite kernel in the general virtually-cyclic classification.

For completeness the quasi-regular representation of Γ on the projective coset space Γ/H, H the cyclic parabolic stabilizer, has convolution norm at most that of the left regular representation for each finite group-ring element: lift finitely supported coset functions to functions uniform on long finite Følner intervals in H, choosing finitely many coset representatives, then the finitely many transition matrix elements converge to those on the coset space. Kesten's theorem applied to the reflected measure convolved with μ gives operator norm θ<1 for averaging the three marked energy-one products, since their relative differences generate a nonamenable group. Restriction of the regular representation to the subgroup is a direct sum of its regular representations, so this applies without requiring the differences to generate all of Γ. Unmarked products are unitary, hence conditional probability of the target coset is ≤θ^J when J blocks are marked (bound its identity-to-target matrix coefficient).

The marker low-count binomial rate as J/n→0 is −log(1−m)/5. It is strictly larger than log R(q), by the second exact polynomial inequality below proving R(q)^5(1−m)<1 for q≥1/2. Thus for some fixed ε>0, Pr(J<εn)=o(Pr(0 is an eigenvalue)). On J≥εn the conditional bound gives intersection ≤θ^(εn) Pr(0 is an eigenvalue). Hence Pr(0 and 1)=o of the sum of marginal probabilities. The −1 and 2 upper bounds of §3 now give the full rational-spectrum asymptotic.

## 5. Reproducible exact polynomial certificates and finite check

At critical t put r=(1+t)^(1/6), x=√2 t/r³,y=(1−t)/r², and R=x+y. For the supersolution inequality, divide 6−17xy−6x³−4y³ by 1−t, using (1−x)/(1−t)=(1+2t)/((1+t)(1+x)); multiply by the positive factor r^5(1+t)(1+x)r^6. The polynomial in r has nonzero coefficients (power, rational part, √2 part):
   (5,−12,0),(8,0,22),(9,−34,0),(11,26,0),(12,0,17),
   (14,0,−50),(15,68,0),(17,−32,0),(18,0,−17),(20,0,32),
   (21,−34,0),(23,20,0),(26,0,−4).
It is positive on [1,1.12247], which contains [1,2^(1/6)].

For the marker inequality take w=((1+t)/2)^(1/6), τ=2^(−1/3), so x=t/w³, y=τ(1−t)/w². Since q≥1/2 implies x≥y, monotonicity of the critical x/y in t gives t≥t_fair>3/7 (check the critical equation at 3/7 exactly, 40960>40824). Hence w>.945. The desired R^5−3x⁴y<1 says w^15+3τ w t⁴(1−t)−(t+τ w(1−t))^5>0 with t=2w^6−1. This polynomial has factor 1−w; its quotient is positive on [.945,1]. Both certificates below use the exact monomial-to-Bernstein transform on their specified rational interval and outward rational radical bounds. The stated lower bound 1/10 for each set of coefficients is exact, not sampling.

```python
from fractions import Fraction as F
from math import comb

def add(*a):
    out={}
    for d in a:
        for idx,c in d.items(): out[idx]=out.get(idx,0)+c
    return {i:c for i,c in out.items() if c}
def sc(k,a): return {i:k*c for i,c in a.items()}
def mul(a,b):
    out={}
    for (i,j),u in a.items():
        for (k,l),v in b.items():
            idx=(i+k,j+l)
            out[idx]=out.get(idx,0)+u*v
    return {i:c for i,c in out.items() if c}
def power(a,n):
    out={(0,0):1}
    for _ in range(n): out=mul(out,a)
    return out
def divide_one_minus_w(a):
    N=max(i for i,j in a); T=max(j for i,j in a); out={}
    for j in range(T+1):
        tot=0
        for i in range(N+1):
            tot+=a.get((i,j),0)
            if i<N and tot: out[i,j]=tot
        assert tot==0
    return out
def bernstein_lower(a,L,R,lo,hi):
    N=max(i for i,j in a); T=max(j for i,j in a)
    q=[[F(0)]*(T+1) for _ in range(N+1)]
    for (i,j),c in a.items():
        for k in range(i+1):
            q[k][j]+=c*comb(i,k)*L**(i-k)*(R-L)**k
    out=[]
    for i in range(N+1):
        v=[sum(q[k][j]*F(comb(i,k),comb(N,k)) for k in range(i+1))
           for j in range(T+1)]
        out.append(sum(c*(lo if c>=0 else hi)**j for j,c in enumerate(v)))
    return min(out)
one={(0,0):1}; w={(1,0):1}; tau={(0,1):1}
P={(i,j):c for i,j,c in [(5,0,-12),(8,1,22),(9,0,-34),(11,0,26),
 (12,1,17),(14,1,-50),(15,0,68),(17,0,-32),(18,1,-17),(20,1,32),
 (21,0,-34),(23,0,20),(26,1,-4)]}
L=F(14142135623730950,10**16); U=L+F(1,10**16); R=F(112247,100000)
assert L**2<2<U**2 and R**6>2
assert bernstein_lower(P,F(1),R,L,U)>F(1,10)
t=add(sc(2,power(w,6)),sc(-1,one))
omt=add(one,sc(-1,t)); u=mul(mul(tau,w),omt)
H=add(power(w,15),sc(3,mul(power(t,4),u)),sc(-1,power(add(t,u),5)))
L=F(7937005259840997,10**16); U=L+F(1,10**16); s0=F(945,1000)
assert L**3<F(1,2)<U**3 and s0**6<F(5,7)
assert bernstein_lower(divide_one_minus_w(H),s0,F(1),L,U)>F(1,10)

# Exact path recurrence check of the returned word counts (fair counting weights).
from collections import defaultdict
N=18; Z=[0,1]+[0]*(N-1); I=[1]+[0]*N
def m(a,b): return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(N+1)]
def plus(a,b): return [x+y for x,y in zip(a,b)]
def geom(a):
    out=I[:]
    for i in range(1,N+1): out[i]=sum(a[j]*out[i-j] for j in range(1,i+1))
    return out
S=[0]*(N+1); A=S[:]
for _ in range(N+1):
    S=plus(Z,m(Z,m(m(A,A),S))); A=plus(Z,m(Z,m(S,A)))
B=m(A,A)
G=geom(m(Z,plus(S,B)))
GF=m(G,plus(m(S,geom(m(S,A))),m(B,geom(m(S,B)))))
states={(1,0):1}; counts=[]
for n in range(1,N+1):
    d=defaultdict(int)
    for (a,b),c in states.items():
        for v in (0,1):
            u,w1=-v*a-b,a
            if u<0 or (u==0 and w1<0): u,w1=-u,-w1
            d[u,w1]+=c
    states=d; counts.append(states.get((0,1),0))
assert GF[1:]==counts
print(counts)
```
The [standalone checker](tridiagonal-rational-check.py) repeats the displayed Python certificate. An independent exact rational implementation derived the first polynomial directly from its displayed substitution and verified the Bernstein lower bounds for both radical polynomials.

## Reviewed companion from the December campaign

Already reviewed companion of admitted K1015. Independently replayed exact Node binary words n≤16 at energies −2..2; parity and congruence checks passed. Do not copy if already present, link retained physical certificate. See [tridiagonal-gap-two-check](tridiagonal-gap-two-check.js).

## Reviewed companion from the December campaign

Already reviewed companion of admitted K1015. Independently replayed weighted fair and (2,3) words through n=11 and larger gap exact word checks, PASS. Link retained physical certificate, not separate theorem. See [tridiagonal-large-gap-check](tridiagonal-large-gap-check.py).

## Reviewed companion from the December campaign

Already reviewed companion of admitted K1015. Independently ran exact rational/Bernstein checker, continuant counts through n=18 ended 34372, PASS. Link retained physical certificate, not separate theorem. See [tridiagonal-rational-check](tridiagonal-rational-check.py).
