# A smaller uniform Heun bound by phase straightening

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r486.md). This is not peer review or formal verification.

This sharpens the count in [the main note](PROOF.md) and [the first polynomial estimate](POLYNOMIAL.md). We keep the hypotheses, notation, scope, and prior-work distinctions of the main note. Parenthetical equation numbers refer to that note.

**Theorem.** Put
$$
 K=1+\left\lceil\sum_{j=0}^3|\alpha_j^2-1/4|\right\rceil .
$$
The number of distinct accessory parameters $q$ with projective monodromy conjugate into $\mathrm{PSU}(2)$ is at most
$$
 10^{110} K^{3/2}.
$$
In fact the estimate is $10^{44} K T$ up to the cutoff below, and $10^{64}K$ above it. Here $T$ is the imaginary part of a fundamental-domain modulus of the branched double cover. We do not claim optimality.

Set
$$
 R=10^{20}\sqrt K,\qquad
 m=\lceil10^{14} R\rceil,\qquad
 T_*=10^{30}m,\qquad M=e^{100R}.
$$
The main improvements are a homotopy count with moving phase coordinates, energy estimates adapted to the row potentials, and a closed formula for the one-row connection coefficient.

## 1. Two periods and an annular trace estimate

Use the elliptic form (1) and periods
$$
 \omega_1=1,\qquad \omega_2=u+iT,\qquad
 u=\theta\pm2\lceil T/2\rceil
$$
with the sign of $\theta$ (either sign at zero), as in §1 of the first polynomial estimate. Thus $T\le|u|\le4T$ and $|\omega_2|\le5T$. Write $\gamma_j(s)=z_j+s\omega_j$, $0\le s\le1$, for the horizontal segment at height $T/4$ and the tilted segment starting at $1/4$. Set $d_1=e^{-3T/2},\ d_2=1$. The potential satisfies
$$
 \sup_s E_j(s)\le 10^{10}K d_j,\qquad
 \int_0^1 E_j(s)|\omega_j|\,ds\le 10^{10}K d_j,\qquad
 E_j(s)=\sup_{|z-\gamma_j(s)|\le 10^{-3}}(|V(z)|+|V'(z)|).
$$
Indeed, even on disks of radius $0.01$ the potential from a row at vertical distance $d$ from the center is bounded by $10^5 K e^{-6d}$. For $d\ge1/32$ use the hyperbolic sine at distance $d-0.01$; for $d<1/32$ use the horizontal clearance $\ge1/4-4d-0.01$ from poles in that row. Cauchy with radius $0.005$ and the sum and integral in (2) give the bounds, allowing a length factor five on the tilted path.

Use the **actual trace** $\chi_j^t$ for potential $tV$, $0\le t\le1$, rather than interpolating the traces. For $|w|\ge R/1000$ put
$$
 p(z)=w\sqrt{1-tV(z)/w^2},\qquad
 \psi_j^t(w)=\int_{\gamma_j} p(z)\,dz=\omega_j w+h_j^t(w)
$$
with the square root close to one. Direct differentiation gives
$$
 |h_j^t|+|w|\,|\partial_w h_j^t|+|\partial_t h_j^t|
       \le 10^{11} K d_j/|w|.                                      \tag{A}
$$
We claim
$$
 |\chi_j^t(w)-2\cos\psi_j^t(w)|
       \le 10^{12} K d_j |w|^{-2} e^{|\Im\psi_j^t(w)|}.              \tag{B}
$$

For clarity about the complex phase, on the convex open $10^{-3}$-tube of $\gamma_j$ consider
$$
 F(z)=\int_{z_j}^z p(\zeta)/w\,d\zeta .
$$
The derivative differs from one by less than $10^{-15}$, so $F$ is one-to-one. Moreover $|F(\gamma_j(s))-s F(\gamma_j(1))|\le 2\cdot10^{10} K/|w|^2$. By Rouché on the circle of radius $0.0005$ about $\gamma_j(s)$ there is a unique nearby $\hat\gamma(s)$ with $F(\hat\gamma(s))=s F(\gamma_j(1))$. These points form a smooth path with the original endpoints, speed at most $2|\omega_j|$, and $p(\hat\gamma(s))\hat\gamma'(s)=\psi_j^t(w)$. The transfer is unchanged by this deformation. In the state $(Y,Y'/p)$, periodic as a change of basis at the endpoints, the generator along this path is a constant rotation generator with speed $\psi_j^t$ plus the diagonal perturbation with entries $0,-(p'/p)\hat\gamma'$. Its perturbation norm integral is at most $4\cdot 10^{10} K d_j/|w|^2$. The ordered-series proof of (3) now gives (B). In particular no monotonicity of the imaginary phase along the original segment is being assumed.

## 2. Homotopy with moving centers

Use the holomorphic equations
$$
 \chi_j^t(w)-(\chi_j^t)^\#(v)=0,\qquad j=1,2,
$$
with $f^\#(v)=\overline{f(\bar v)}$. At any common zero with $L=\max(|w|,|v|)\ge R$, the smaller modulus exceeds $L/100$. Indeed the larger coordinate has absolute imaginary projection at least $L/10$ for the horizontal period or $TL/10$ for the tilted one, using conjugate periods for $v$. By (A)–(B) the corresponding trace has modulus at least $\tfrac12 e^{L/20}$ or $\tfrac12 e^{TL/20}$, respectively; in the second alternative the projection is actually $\ge0.59TL$ if the horizontal one fails, so we can use $\tfrac12 e^{TL/5}$. At the smaller coordinate of modulus $l$, each trace is bounded by $2\exp(|\omega_j|(l+10^5\sqrt K))$. Use the state $(Y,Y'/(l+10^5\sqrt K))$ and the sup bound of §1. This proves the assertion. The same large-coordinate lower bounds show that any candidate at $t=1$, for which both traces are in $[-2,2]$, has $|w|<R$, for every $T$.

For a common zero with $L\ge R$, apply the sine product estimate of §3 of the main note to (B) for the phases at $w,v$. For each $j$ there is a sign $\epsilon_j$ and an integer $n_j$ with
$$
 |\psi_j^t(w)+\epsilon_j(\psi_j^t)^\#(v)-2\pi n_j|
 <10^{-9}\begin{cases}1/T,& j=1,\\ 1,&j=2.\end{cases}             \tag{C}
$$
Indeed the smaller truncated distance is at most $(50\cdot10^{12}K d_j/(R/100)^2)^{1/2}$.

Partition $[0,1]$ into $p_0\le 1+10^{25}KT/R$ subintervals of length at most $R/(10^{25}KT)$. On one such subinterval freeze the phases at its left endpoint $t_0$. Equation (A) shows that all the above zeros throughout this subinterval satisfy (C) for the frozen phases with $10^{-8}$ in place of $10^{-9}$, since the extra error is at most $2\cdot10^{-12} d_j/T$.

For each pair of signs and each integer pair, form the set defined by these enlarged frozen inequalities and $L\ge R,\ \min(|w|,|v|)\ge R/100$. Each nonempty set has diameter less than $10^{-6}/T$ in the maximum norm, while different integer pairs for the same signs have separation at least $1/(2T)$. Here is a verification. On $|w|\ge R/100$, $h_j^{t_0}$ has Lipschitz constant at most $10^{-20}d_j$ by (A): integrate on the straight segment if the two points are within $R/200$ and otherwise use the size bound. For two pairs at distance $D$ in the same set, the differences of the two linear forms in (6) therefore have moduli at most
$$
 2\cdot10^{-8}/T+2\cdot10^{-20}d_1D,\qquad
 2\cdot10^{-8}+2\cdot10^{-20} D .
$$
The absolute determinants are $2T,2|u|\ge2T$; multiplying the first bound by $5T$, adding the second and dividing by $2T$ bounds $D$, proving the diameter estimate. For distinct indices, a phase sum must change by at least $2\pi-3\cdot10^{-8}$; its Lipschitz constant is at most $10T+2\cdot10^{-20}$.

Take one center in each nonempty set and open balls of radius $10^{-4}/T$ around them. As in §3 of the main note, a connected cluster contains at most four distinct centers. For $a\ge 2R$ take the union of the open radius-$a$ ball and all clusters meeting it. This open set contains every point of norm less than $a$, lies in the ball of radius $a+10^{-3}/T$, and has no boundary zero throughout the subinterval: any such zero would be strictly inside one of the cluster balls. Let $N(t,a)$ count the zeros of norm $<a$ with multiplicity. By the compactness and degree argument of that section, for the two endpoints of each subinterval,
$$
 N(t_1,a)\le N(t_0,a+10^{-3}/T).
$$
This argument also ensures finiteness inside each ball. Since $10^{-3}p_0/T<R$, iteration gives
$$
 N(1,2R)\le N(0,3R)\le16(4R+1)(20TR+1)<10^{44}KT.
$$
The middle estimate uses the free lattices (6), as in §1 of the first polynomial estimate. This proves the required count when $T\le T_*$.

## 3. Transfer bounds in the cusp

Suppose $T>T_*$. Revert to $\omega_2=\tau+2$ and the notation of §§4–5 of the main note, replacing $B$ there by $R$. Keep $b=1/100$, $r=10^{-5}$. We justify (7)–(17) with the smaller cutoff and $M=e^{100R}$. We still have $M^{100}(1+T)^{100}<e^{T/10^6}$; estimates (7) and the fixed-neighborhood version of (12) follow as in §2 of the first polynomial estimate once the row estimates hold. In (7) use the factor $10^4 K e^{-3T/2}$ for the horizontal perturbation, not an exponential in $K$. The issue is that bounding the row transfers by $e^{C K}$ would no longer suffice.

On each vertical row segment consider the model potential $W_j(t)$, its truncation to $|t|\le T/8$, or the actual potential, which differs from the model by at most $10^4K e^{-3T/2}$ for $|t|\le T/4$. Write $\widetilde W$ for any of these potentials on its domain. The vertical equation is
$$
 \ddot Y=(w^2-\widetilde W)Y.
$$

**Region of (8).** In the diagonal basis of (11), all transfers on subintervals $[s,t]$ normalized by $e^{-w(t-s)}$ have norm at most $e^R$. To see this put
$$
 a_0=100\sqrt K,\qquad L=\tfrac13\log^+(a_0/|w|).
$$
On $|t|\ge L$ the integral of $|W_j|/|w|$ over both tails is at most $1000K e^{-6L}/|w|\le |w|/10$. The actual potential adds at most one to the integral since $|w|\ge b/4$. Thus the two exterior pieces together cost at most $e^{0.3R+1}$ by normalized free propagation. If $L>0$, on $|t|\le L$ use the state $(Y,\dot Y/a(t))$ with $a(t)=a_0 e^{-3|t|}\ge |w|$. The generator has norm at most $3a(t)+3$ almost everywhere: $|\widetilde W|\le 0.2a(t)^2+10^4K e^{-3T/2}$, and the logarithmic derivative of $a$ has modulus three. The integral of this bound is at most $200\sqrt K+6L$. The changes to and from the diagonal basis cost a factor at most $10^6\sqrt K$ each, since its columns in these coordinates are $(1,\pm w/a(t))^t$. Normalization costs nothing as $\Re w>0$. Together these estimates prove the stated $e^R$ bound on any subinterval.

Consequently $|B_j(w)|\le e^R$ in this region: take the first entry of the model transfer as the endpoints tend to infinity in (10). For normalized transfers the difference estimate is now $e^{2R}$ times the integral of the norm of the coefficient change, by variation of constants with the actual and replacement propagators on the two sides. In particular cutting to $|t|\le T/8$ costs at most
$$
 e^{2R}\cdot400(10^4 KT e^{-3T/2}+1000 K e^{-3T/4})
$$
for either the actual transfer or the model first entry. The outside free factors can then be replaced by $P_+$ at a total cost at most $2e^R e^{-T/1600}$. This gives (11). With the two joins, of free norm $\le e^{4R}$ and error $\le e^{-T}$ each, we obtain (8) and the required coefficient bounds.

**Region of (9).** For $|w|\le0.05$ use the interaction state $G(-t)(Y,\dot Y)^t$ of the main note. All subinterval transfers in this state have norm at most $e^R$. Indeed set $L=\tfrac12\log a_0$. On $|t|\ge L$ the integral of the model interaction norm is at most
$$
 8000K\int_{|t|\ge L}(1+|t|)^2 e^{-5.9|t|}\,dt\le 8000K e^{-4L}\le1
$$
using $(1+t)^2\le2e^{1.9t}$ for $t\ge0$. The extra interaction from the other rows on the actual interval has integral less than one as well, by the estimate in the proof of (9). On $|t|\le L$ use the same scaled state as above with $a(t)=a_0 e^{-2|t|}\ge1$. Its generator again has norm at most $3a(t)+3$. Each conversion to or from the interaction state has norm at most $2a_0(1+L)e^{0.05 L}$. This proves the claim. Variation of constants now costs at most
$$
 e^{2R}\cdot8\cdot10^4 K(1+T)^4 e^{-1.4T}<e^{-T}
$$
to replace the actual interaction transfer by $S_j$, including the model tails. Thus (9), its coefficient estimates, and the small-disk bound on $J$ follow as before.

These replacements give exactly the test functions of (12)–(17), with the coefficients bounded by $e^{2000R}$ on the $4r$-neighborhood and the holomorphic error bounded by $e^{-T/10^5}$ on the fixed $\eta=10^{-8}$ neighborhood, as in §2 of the first polynomial estimate. We use (4) with $R$ in place of $B$ by §2 above.

## 4. Computation of the one-row coefficient

We give the connection calculation to fix the phases and normalizations. For the two parameters of row $j$ write $k_{j0}=\alpha^2-1/4$, $k_{j1}=\alpha'^2-1/4$. With $\xi=w/\pi$, the coefficient (10) satisfies
$$
 B_j(w)=
 \frac{2^{1-2\xi}\pi\,\Gamma(1+\xi)\Gamma(\xi)}
 {\displaystyle\prod_{\epsilon,\delta=\pm1}
 \Gamma((1+\xi+\epsilon\alpha+\delta\alpha')/2)}
 \qquad(\Re w>0).                                                 \tag{D}
$$
In products of reciprocals of gamma functions we use the entire reciprocal, including at its zeros.

First take real $w>0$ and generic real parameters, so there are no integral exponent differences in the calculation. In the diagonal basis, the solution normalized at $t\to-\infty$ by $Y\sim e^{wt}$, $\dot Y\sim we^{wt}$ has vector $e^{wt}(e_1+o(1))$ there. Its growing coefficient at $+\infty$ is $B_j$: after removing $e^{wt}$ the integral equation starts with $e_1$ and uses the contractive free matrices $D(t)$ of (10). Taking the limit of the initial point at $-\infty$ is justified by the integrable perturbation and the ordered-series bound in (10); the initial $o(1)$ has vanishing effect. The first component at $+\infty$ thus tends to (10), and the second to zero by dominated convergence.

On $z=1/4+it$ use
$$
 X=\sin^2(\pi z)=(1+i\sinh(2\pi t))/2,\quad
 A=\tfrac14+\alpha/2,\quad \widetilde A=\tfrac14-\alpha/2,\quad
 C=\tfrac14+\alpha'/2,\quad \lambda=\xi/2 .
$$
Here $A$ is local notation, not the coefficient of the Heun equation. Substitution gives the equation
$$
 X(1-X)Y_{XX}+(1/2-X)Y_X+
 \left(\lambda^2-\frac{k_{j0}}{4X}-\frac{k_{j1}}{4(1-X)}\right)Y=0 .
$$
A basis is $H_A,H_{\widetilde A}$ with
$$
 H_A=X^A(1-X)^C\,{}_2F_1(a,b;c;X),
 \quad a=A+C+\lambda,\ b=A+C-\lambda,\ c=1/2+2A ,
$$
using principal branches continued along $\Re X=1/2$. In this section $a,b,c$ are hypergeometric parameters. Their Wronskian in $t$, in the indicated order and with $W(f,g)=f\dot g-\dot f g$, equals $-2\pi i\alpha$: in $X$ it is $-\alpha[X(1-X)]^{-1/2}$ by the exponents at zero and the equation; $\dot X=2\pi i\sqrt{X(1-X)}$ along the path.

At $t\to\pm\infty$ denote by $g_A^\pm$ the coefficient of the growing solution normalized by $e^{w|t|}$. By the [Gauss connection formula, DLMF (15.8.2)](https://dlmf.nist.gov/15.8.E2), converting the normalized hypergeometric function there to the ordinary one,
$$
 g_A^\pm=4^{-\lambda}e^{\pm i\pi(A-\lambda/2)} C_A,\qquad
 C_A=\frac{\Gamma(c)\Gamma(2\lambda)}{\Gamma(a)\Gamma(c-b)}.
$$
Indeed the growing term uses $(-X)^{-b}$, $|X|\sim e^{2\pi|t|}/4$, and the limiting arguments of $X,1-X,-X$ are respectively $\pm\pi/2,\mp\pi/2,\mp\pi/2$. The same formula holds with $A$ replaced by $\widetilde A$ throughout.

If $d_A^-$ denotes the complementary coefficient of the decaying solution at $-\infty$, then the determinant
$$
 d_A^-g_{\widetilde A}^- - g_A^- d_{\widetilde A}^-=i\pi\alpha/w
$$
by the Wronskian: the normalized decaying and growing Frobenius solutions there have Wronskian $-2w$. Combining the two basis functions to give normalized decay at $-\infty$ now gives
$$
 B_j(w)=\frac{w}{i\pi\alpha}
 \big(g_{\widetilde A}^-g_A^+-g_A^-g_{\widetilde A}^+\big)
 =\frac{2w\sin(\pi\alpha)}{\pi\alpha}\,4^{-2\lambda} C_A C_{\widetilde A}.
$$
Using $\Gamma(1+\alpha)\Gamma(1-\alpha)=\pi\alpha/\sin(\pi\alpha)$ yields (D). The ordered series (10) gives continuity in the real parameters on compact sets with $w>0$, so exceptional parameters follow by limits, and holomorphy extends the identity to $\Re w>0$.

## 5. A uniform small-disk lower bound and completion

Multiplying the two factors (D) yields
$$
 P(w)=
 \frac{4\pi^4\,2^{-4\xi}\Gamma(1+\xi)^4}
 {\displaystyle\prod_{\text{rows }j}\prod_{\epsilon,\delta=\pm1}
 \Gamma((1+\xi+\epsilon\alpha_{j0}+\delta\alpha_{j1})/2)} ,          \tag{E}
$$
where $\alpha_{jl}$ denotes the corresponding nonnegative row parameter. This includes $\Re w=0$ near zero by analytic continuation as in (9).

We use the elementary estimate
$$
 \big|\log|\Gamma(z)|-(\Re z)\log R\big|\le 20R
 \quad\text{if}\quad |\Re z|\le2R,\quad 10^{-8}\le|\Im z|\le0.001 .
$$
Indeed translate by an integer to $1\le\Re z_0<2$ with $z=z_0+n$. On this strip with the given imaginary bound, $0.1\le|\Gamma(z_0)|\le2$. This follows from the integral, since the real-argument integral is at least $\int_1^2 e^{-s}ds$ and the change is at most $0.001\int_0^\infty (1+s)|\log s|e^{-s}ds<0.01$. For $n\ge0$ the recurrence product has modulus between $n!$ and $(4R)^n$. For $n=-l<0$ the divisor product has modulus between $10^{-16}(\max(l-2,0))!$ and $(4R)^l$, because only its first two factors may be small. Using $k!\ge e^{-R}R^k$ and $|n|\le3R$ proves the estimate.

For $w=y\pm ir/2$, $0\le y\le R+3$, every gamma argument of (E) meets these conditions. The sums of the real parts in numerator and denominator, counted with multiplicity, agree, so the terms in $\log R$ cancel exactly. Hence
$$
 |P(y\pm ir/2)|\ge e^{-300R}.
$$
Also $|\sin(2\beta(y\pm ir/2))|\ge r/2$. For any real testing coordinate $x$, evaluate (13), (14), or (17) at $x+ir/2$. All the corresponding arguments of $P$ and sine are of the above type. Exactly as in §3 of the first polynomial estimate there are at most ten factors and the denominator is bounded by $(2R)^8$. Thus
$$
 \sup_{|z-x|\le r}|F_0(z)|\ge e^{-10^4R}\ge e^{-m/1000}.
$$

This is precisely the lower bound needed in §§4–5 of the first polynomial estimate. The filter and interpolation proof there applies with $R$ in place of $B$: it uses only the last lower bound, the coefficient bound $e^{2000R}$, the fixed holomorphic error estimate from §3 above, $m\ge10^{14}R$, and $T>10^{30}m$. There are fewer than $2R+5$ intervals of total length less than $3R$. Counting at most two values of $w^2$ per tested real coordinate gives fewer than $10^9 Rm<10^{64} K$ candidates in the cusp. For $T\le T_*$ the estimate of §2 is at most $10^{44} K T_*<10^{110} K^{3/2}$. This completes the proof.
