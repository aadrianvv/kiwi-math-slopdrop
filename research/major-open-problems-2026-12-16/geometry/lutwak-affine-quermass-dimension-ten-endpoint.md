# The exceptional 10-dimensional affine-quermass endpoint is locally positive

Research manuscript, December 18, 2026. Companion to [the sharp local Hessian and cubic threshold](lutwak-affine-quermass-local-threshold.md). This is not a global claim in dimension ten.

**Theorem.** In a sufficiently small Hausdorff neighborhood of every ellipsoid in \(\mathbb R^{10}\), every convex body \(K\) satisfies \(I_1(K)\ge I_2(K)^{1/2}\), with equality only for ellipsoids. There is no regularity or symmetry assumption. More precisely, normalize by an affine map so that \(h_K=1+z+w\), with harmonic degrees \(0,1,2\) absent, \(z\) of harmonic degree four, and \(w\perp {\cal H}_4\). Denote spherical harmonic projection by \(\Pi_\ell\). Then, with a uniform positive constant \(c\), the logarithmic gap is at least
\[
 c\left(\|w-w_*(z)\|_{H^1}^2+\|z\|_2^4\right),
 \qquad w_*(z)=-\tfrac32\Pi_6(z^2)-\tfrac{441}{250}\Pi_8(z^2).
 \tag{1}
\]
This is genuinely fourth, not second, order along the exceptional harmonic directions.

[Lutwak's conjecture as stated in Gardner, Problem 9.5, and its author update pp. 48–49](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=49) ask the global affine Alexandrov–Fenchel ordering. [Chen–Li–Wang, 2026, Prop. 3.2 and Eq. (1.6)](https://arxiv.org/html/2604.26828v1) identify a quartic-harmonic second-order instability above the strict threshold \(n>(m+2)(k+2)-2\), leaving the threshold itself. Our companion proves local positivity below that threshold and cubic counterexamples at all equality triples other than \((10,1,2)\); both quadratic and cubic terms vanish on the fourth-harmonic space at this remaining triple. Here we establish the local inequality nevertheless, under the weaker Hausdorff topology in this particular case. The numerical tensor coefficients below have a self-contained exact rational replay.

## 1. A normal form at the exceptional pair

Write \(\mathcal F(f)=\log(I_1(K)/I_2(K)^{1/2})\) at \(h_K=1+f\), with dimension \(n=10\). The common ambient volume term cancels. Set \(L f(u)=(f(u)+f(-u))/2\), and on each two-plane \(F\) define
\[
 M_f(F)=\mathbb E_{\theta} f|_{S_F},\qquad
 Q(f,g)(F)=\mathbb E_{\theta}(fg-f'g')|_{S_F},
\]
where prime is circular arclength differentiation. The exact normalized projection volumes are \(1+Lf\) and \(1+2M_f+Q(f,f)\), respectively (the second is the planar area formula \(\tfrac12\int(h^2-h'^2)d\theta\)). Thus
\[
 {\cal F}(f)= -\tfrac1{10}\log \mathbb E_u(1+Lf(u))^{-10}
              +\tfrac1{20}\log \mathbb E_F(1+2M_f+Q(f,f))^{-10}.
 \tag{2}
\]
The planar formula holds for arbitrary convex supports by smooth approximation and \(H^1\) convergence of planar supports, or first for smooth \(h\) by integration by parts from the support parametrization. For ambient \(W^{1,\infty}\) functions the restrictions and derivatives here agree almost everywhere by disintegration over the uniform point of the great circle; equivalently (2) and its estimates can first be proved for smooth functions and passed through rotation smoothing. Haar measures are probabilities throughout.

By the companion's Hessian formula, once degrees \(0,1,2\) are removed, the quadratic form \(q(w)\) of (2) controls \(\|w\|_{H^1}^2\) on the complement of degree four and vanishes on degree four without cross terms. In degrees six and eight its coefficients against normalized squared \(L^2\) norms are \(q_6=16/13\) and \(q_8=125/39\).

Let \(C_3\) and \(C_4\) mean the ordinary cubic and quartic Taylor terms, including their factorial denominators. The cubic \(C_3(z)\) vanishes identically on \({\cal H}_4\). In fact all invariant trilinear forms on trace-free symmetric tensors of degrees \(4,4,4\) obtained here are proportional to \(\int z_1z_2z_3\), since pairings cannot contract within an individual tensor and each pair of tensors must share two contractions. One may see that only pairings enter directly: expand all projected trilinear terms into tensor contractions against a uniform orthonormal two-frame, and integrate with conditional sphere pairings as in §2. The same argument applies to degrees \(4,4,\ell\): the three cross-pair counts are uniquely determined, no contribution is possible for odd \(\ell\) or \(\ell>8\), and when the counts are feasible the invariant is proportional to \(\int z_1z_2 w_\ell\), since that integral contains the indicated contraction with nonzero coefficient. For \(z=u_1^4-3u_1^2/7+1/56\) the pure cubic coefficient, directly from (2), is
\[
 11\big[2\mathbb E z^3+\mathbb E_F(M_z Q(z,z))-8\mathbb E_F M_z^3\big]=0
\]
using the respective moments \(143/3073280,-17/307328,29/6146560\). As \(\mathbb E z^3\ne0\), the invariant cubic form vanishes on all fourth harmonics.

The coefficient linear in \(w\) of the quartic term along \(f=t z+t^2w\) (i.e. the cubic interaction of \(z,z,w\)) is
\[
 \Gamma(z,w)=\frac{48}{13}\langle\Pi_6(z^2),w\rangle+
             \frac{147}{13}\langle\Pi_8(z^2),w\rangle .
 \tag{3}
\]
Here degrees \(0,1,2,4\) of \(w\) are absent by normalization/decomposition. To verify the constants in (3), the exact coefficient from (2) before using invariance is
\[
 66\,\mathbb E_u z^2 w+
 11\,\mathbb E_F \left[M_w Q(z,z)+2M_z Q(z,w)\right]
  -264\,\mathbb E_F M_z^2 M_w ,
\]
when \(w\) is even. Take the monic zonal harmonics in \(s=u_1^2\)
\[
 g_6=s^3-\tfrac56s^2+\tfrac5{32}s-\tfrac5{1344},\qquad
 g_8=s^4-\tfrac{14}{11}s^3+\tfrac{21}{44}s^2-\tfrac7{132}s+\tfrac7{8448}.
\]
For the listed zonal \(z\), \(\Pi_6 z^2=(32/77)g_6\), \(\Pi_8z^2=g_8\); this follows by the highest two coefficients after subtracting \(g_8\) and by orthogonality of zonal degrees. The two values of the displayed interaction are \(1/27440\), \(49/3604480\), respectively. For a direct finite moment evaluation, on each great circle replace \(s\) by \(\rho\cos^2\theta\) where \(\rho=|P_F e_1|^2\), expand \(\cos^{2a}\theta\) with constant coefficient \(\binom{2a}a/4^a\) and cosine \(2j\) coefficient \(2\binom{2a}{a-j}/4^a\), and compute \(Q\) using those coefficients with multiplier \(1-(2j)^2\) and nonconstant cosine squared norm \(1/2\). Then apply \(\mathbb E\rho^r=(1)_r/(5)_r\) and \(\mathbb E s^r=(1/2)_r/(5)_r\) for the spherical mean. Dividing by the respective \(\langle \Pi_\ell z^2,g_\ell\rangle\) yields (3).

Consequently the order-four normal form is
\[
 q(w)+\Gamma(z,w)+C_4(z)
 =q(w-w_*(z))+
 \underbrace{\left[C_4(z)-\tfrac{16}{13}(\tfrac32)^2\|\Pi_6 z^2\|_2^2
                         -\tfrac{125}{39}(\tfrac{441}{250})^2\|\Pi_8 z^2\|_2^2\right]}_{\mathcal B(z)} .
 \tag{4}
\]

## 2. Exact positivity of the effective quartic

Represent \(z(u)=T(u,u,u,u)\) with a real symmetric trace-free rank-four tensor \(T\). For \(a+b+c=4\), write \(J_{abc}\) for the contraction of four copies of \(T\) with respectively \(a\) indices paired on each of \((12,34)\), \(b\) on each of \((13,24)\), and \(c\) on each of \((14,23)\). Its value depends only on the unordered triple. The exact result is
\[
 {\cal B}(z)=
 \frac{1983}{500500000}J_{400}+\frac{894}{15640625}J_{310}
 +\frac{4617}{62562500}J_{220}-\frac{729}{15640625}J_{211}.
 \tag{5}
\]
Thus \({\cal B}(z)\ge c'\|z\|_2^4\). In fact \(J_{400}=\|T\|^4\), \(J_{310}\) is the squared norm of the one-index Gram matrix of \(T\), and \(J_{220}\) is the squared norm of \(U_{ij,kl}=\sum_{a,b}T_{abij}T_{abkl}\). The \(J_{211}\) term is the scalar product between \(U_{ij,kl}\) and its permutation \(U_{ik,jl}\), so \(|J_{211}|\le J_{220}\), and its negative coefficient is strictly dominated by the positive \(J_{220}\) coefficient. Tensor norm and normalized \(L^2\) norm of \(z\) satisfy \(\|z\|_2^2=24\|T\|^2/(10\cdot12\cdot14\cdot16)\) by the same sphere pairings.

Here are the algebraic identities and exact replay for (5). For a uniform orthonormal frame \((u,v)\) abbreviate
\((A,B,C,D,E)=(T(u^4),T(u^3 v),T(u^2v^2),T(uv^3),T(v^4))\).
On its unit circle the Fourier constant is \(M=3(A+2C+E)/8\). The frequency-two cosine/sine pair is \(((A-E)/2,B+D)\) and the frequency-four pair is \(((A+E-6C)/8,(B-D)/2)\). If their squared norms are \(V_2,V_4\), then \(Q=M^2-3V_2/2-15V_4/2\). Taylor expansion of (2), with the second-order gap zero on \({\cal H}_4\), gives
\[
 C_4(z)=
 \mathbb E_{(u,v)}\left[\tfrac{11}{4}Q^2-132M^2Q+572M^4-\tfrac{143}{2}A^4\right]
       -\tfrac{605}{4}(\mathbb E_u z^2)^2 .
 \tag{6}
\]
In (6) the final term accounts for the two logarithms, because their quadratic coefficients before taking logs have ratio two. The other two fourth-order forms in (4) are computed as
\[
 \|\Pi_\ell z^2\|_2^2=
 d_\ell\mathbb E_{u,u'}[z(u)^2z(u')^2 P_\ell(u\cdot u')],
 \quad d_\ell=\dim{\cal H}_\ell ,
\]
by the spherical addition formula, with \(P_\ell\) the Gegenbauer polynomial divided by its value at one. Write \(u'=\tau u+\sqrt{1-\tau^2}v\) with independent first-coordinate variable \(\tau\) from \(\mathbb S^9\); expand the two factors \(z(u')\) into the five tensor entries and integrate \(\tau\) by the beta moments.

To calculate every frame monomial in (6) and in these projection norms, condition on \(u\). Pair the \(v\)-slots, using projector \(I-uu^\top\) and denominator \((n-1)(n+1)\cdots\) for its uniform sphere law on \(u^\perp\). Each pair is either a direct Kronecker contraction or contributes two more \(u\)-slots with a minus sign. Then pair the remaining \(u\)-slots, with sphere denominator \(n(n+2)\cdots\). A pairing within a tensor vanishes by trace-freeness. Four vertices all of total valence four force opposite pairs to have equal edge counts, so the only surviving contractions are the listed four unordered types. If \(r_i\) labeled \(u\)-slots remain at vertex \(i\), the number of pairings with prescribed remaining edge counts \(c_{ij}\) is \(\prod r_i!/\prod c_{ij}!\), which is used in the code. This recipe gives both the correctness and a finite exact check of (5), without spectral approximation or optimization.

## 3. Uniform Hausdorff-local comparison

Let \(\delta=\|f\|_{W^{1,\infty}}\) be small after the affine normalization. In (2), \(1+Lf\) and \(1+2M_f+Q(f,f)\) lie uniformly near one. The second derivative of \(\mathcal F\) at \(f\), as a quadratic form on \(w\), differs from its second derivative at zero by at most \(C\delta\|w\|_{H^1}^2\). Indeed the first derivative of the area expression is \(2M_w+2Q(f,w)\); its difference from \(2M_w\) is bounded by \(C\delta R_2(|w|+|\nabla_F w|)\). Its second derivative is the fixed \(2Q(w,w)\). Square the first-derivative bound using Jensen, bound the second derivative by \(C R_2(w^2+|\nabla_F w|^2)\), and average the powers; upper bounds become \(C\|w\|_{H^1}^2\). All scalar derivatives of the negative powers and logarithms are Lipschitz on the fixed compact ranges, which yields the additional factor \(\delta\) for the difference. The length expression is the simpler linear case.

Now \(z\in{\cal H}_4\) lies in a fixed finite-dimensional space, so all its differentiable norms are bounded by constants times \(\|z\|_2\). Taylor-expand (2) first along \(f=z\), obtaining \(C_4(z)+O(\|z\|_2^5)\), and its first derivative on \(w\), obtaining \(\Gamma(z,w)+O(\|z\|_2^3\|w\|_{H^1})\). The derivative estimate follows from ordinary power expansion, with one integrable \(w\) or one first tangential derivative of \(w\) and all the \(z\) factors bounded pointwise. The lower terms vanish by the normalized first variation and Hessian kernel. Integrate the second derivative on the line \(z+s w\) using the preceding \(H^1\) bound. Young's inequality and \(\|z\|_2\le C\delta\) now give
\[
 {\cal F}(z+w)=q(w)+\Gamma(z,w)+C_4(z)
     +O\big(\delta(\|w\|_{H^1}^2+\|z\|_2^4)\big).
\]
The finite-degree correction \(w_*\) has \(\|w_*\|_{H^1}=O(\|z\|_2^2)\). Thus (4)–(5) and sufficiently small \(\delta\) absorb the entire error, proving (1). Taking \(f=t z+t^2 w_*(z)\) along any nonzero fourth harmonic gives \({\cal F}=t^4{\cal B}(z)+O(t^5)\), so the fourth order is sharp.

Finally \(C^0\) support closeness is Hausdorff closeness. The affine harmonic normalization in the companion works already at \(C^0\): in its finite coefficient integrals change variables \(u\mapsto T^\top u/|T^\top u|\) to move the transformation to a smoothly varying weight, uniformly for nearby continuous supports. The derivative in scale and traceless symmetric \(T\) at the ball is an isomorphism onto degrees \(0,2\), so implicit inversion applies without differentiating the support itself. Translate away degree one afterwards. For a support with \(\|h-1\|_\infty\le\epsilon\), its body lies between the concentric balls of radii \(1-\epsilon,1+\epsilon\). At almost every supporting normal the supporting point \(h(u)u+\nabla h(u)\) has norm \(\le1+\epsilon\), giving \(|\nabla h|\le2\sqrt\epsilon\). Thus the uniform smallness of \(\delta\) follows from Hausdorff closeness after normalization. Approximate by smooth supports if needed and pass in the \(H^1\) estimates (rotation smoothing gives strong \(H^1\) convergence). Affine invariance carries the result to every fixed ellipsoid. The inequality forces \(z=w=0\) in the normalized slice when equality holds. Global dimension ten remains outside the theorem.

## Exact coefficient replay (Python standard library)

The code outputs the four coefficients in (5), in order. It asserts the separate contribution of (6), the two squared harmonic projections, and final strictness. All arithmetic is rational.

```python
from fractions import Fraction as F
from math import factorial, comb, prod
from functools import cache
from itertools import combinations, product
from collections import defaultdict

n = 10
edges = list(combinations(range(4), 2))
types = ((4,0,0), (3,1,0), (2,2,0), (2,1,1))
targets = [((a,b,c,c,b,a), tuple(sorted((a,b,c), reverse=True)))
           for a in range(5) for b in range(5-a) for c in [4-a-b]]

@cache
def contractions(q):
    # q_i is the number of second-frame-vector slots in tensor i.
    if sum(q) % 2:
        return {}
    if sum(q) > 8:
        return contractions(tuple(sorted(4-x for x in q)))
    slots = [i for i,d in enumerate(q) for _ in range(d)]
    den_v = prod(n-1+2*i for i in range(len(slots)//2))
    out = defaultdict(F)

    def finish(fixed, sign):
        u = [4]*4
        for edge, p in zip(edges, fixed):
            for i in edge:
                u[i] -= p
        den = den_v * prod(n+2*i for i in range(sum(u)//2))
        num = sign * prod(map(factorial, u))
        for counts, typ in targets:
            rest = [a-b for a,b in zip(counts, fixed)]
            if min(rest) >= 0:
                out[typ] += F(num, den*prod(map(factorial, rest)))

    def rec(v, fixed, sign):
        if not v:
            finish(fixed, sign)
            return
        i = v[0]
        for j in range(1, len(v)):
            w = v[1:j]+v[j+1:]
            h = v[j]
            # In the projector delta - u*u: the -u*u term.
            rec(w, fixed, -sign)
            # The delta term within a tensor vanishes by trace-freeness.
            if i != h:
                p = edges.index((min(i,h),max(i,h)))
                new = list(fixed); new[p] += 1
                rec(w, tuple(new), sign)

    rec(slots, (0,)*6, 1)
    return out

def combine(out, new, c):
    for k in types:
        out[k] += c*new.get(k, 0)

def sc(c, p):
    return {k:c*v for k,v in p.items() if c*v}
def plus(*pp):
    out=defaultdict(F)
    for p in pp:
        for k,v in p.items(): out[k]+=v
    return {k:v for k,v in out.items() if v}
def mult(p,q):
    out=defaultdict(F)
    for i,a in p.items():
        for j,b in q.items():
            out[tuple(u+v for u,v in zip(i,j))]+=a*b
    return {k:v for k,v in out.items() if v}
def sq(p):
    return mult(p,p)
def eval_pol(p):
    out=defaultdict(F)
    for ex,c in p.items():
        q=tuple(i for i,m in enumerate(ex) for _ in range(m))
        assert len(q)==4
        combine(out, contractions(q), c)
    return out

a,b,c,d,e=({tuple(int(i==j) for i in range(5)):F(1)} for j in range(5))
M=sc(F(3,8),plus(a,sc(2,c),e))
V2=plus(sc(F(1,4),sq(plus(a,sc(-1,e)))),sq(plus(b,d)))
V4=plus(sc(F(1,64),sq(plus(a,e,sc(-6,c)))),
        sc(F(1,4),sq(plus(b,sc(-1,d)))))
Q=plus(sq(M),sc(F(-3,2),V2),sc(F(-15,2),V4))
pure=eval_pol(plus(sc(F(11,4),sq(Q)),sc(-132,mult(sq(M),Q)),
                   sc(572,sq(sq(M))),sc(F(-143,2),sq(sq(a)))))
pure[types[0]]-=F(605,4)*F(24,prod(n+2*i for i in range(4)))**2

def ggn(l):
    p,q=[F(1)],[F(0),F(8)]
    for j in range(1,l):
        u=[F(0)]*(j+2)
        for i,x in enumerate(q): u[i+1]+=F(2*(j+4),j+1)*x
        for i,x in enumerate(p): u[i]-=F(j+7,j+1)*x
        p,q=q,u
    return [x/sum(q) for x in q]

def beta(i,j):
    if i%2: return F(0)
    m=i//2
    return F(prod(2*s+1 for s in range(m))*prod(n-1+2*s for s in range(j)),
             prod(n+2*s for s in range(m+j)))

def hyp(l):
    P=ggn(l)
    dim=comb(n+l-1,l)-comb(n+l-3,l-2)
    out=defaultdict(F)
    for i,h in product(range(5),repeat=2):
        v=i+h
        if v%2: continue
        coeff=sum(c*beta(8-v+j,v//2) for j,c in enumerate(P))
        combine(out, contractions(tuple(sorted([0,0,i,h]))),
                dim*comb(4,i)*comb(4,h)*coeff)
    return out

six,eight = hyp(6),hyp(8)
assert tuple(pure[k] for k in types)==(
    F(1697,275968000),F(827,8008000),F(6717,64064000),F(51,16016000))
assert tuple(six[k] for k in types)==(
    F(-1,42688800),F(1,203280),F(-1,254100),F(1,36300))
assert tuple(eight[k] for k in types)==(
    F(661,2927232000),F(149,45738000),F(57,13552000),F(-9,3388000))
eff=pure.copy()
combine(eff,six,-F(16,13)*F(3,2)**2)
combine(eff,eight,-F(125,39)*F(441,250)**2)
wanted=(F(1983,500500000),F(894,15640625),
        F(4617,62562500),F(-729,15640625))
assert tuple(eff[k] for k in types)==wanted
assert wanted[0]>0 and wanted[1]>=0 and wanted[2]>abs(wanted[3])
print(*(str(x) for x in wanted))

```
