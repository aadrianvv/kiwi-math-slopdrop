# Shifted additive congruences on the Gaussian integers

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r466.md). This is not peer review or formal verification.

Proposed proof. See the [scope and literature review](../../../review/reports/r466.md).

## 1. Statement and source

Write $\mathcal O=\mathbb Z[i]$, $\mathrm N(z)=|z|^2$. An additive function on $\mathcal O\setminus\{0\}$ satisfies $F(zw)=F(z)+F(w)$ when $z,w$ are coprime in $\mathcal O$; completely additive means this holds without the coprimality condition.

**Theorem.** Let $r\ge1$ and let $F_0,\ldots,F_{r-1}$ be additive functions on the nonzero Gaussian integers with values in an abelian group. Suppose
$$
 \sum_{j=0}^{r-1} F_j(z+j)=0
 \quad\big(z\in\mathcal O\setminus\{0,-1,\ldots,-(r-1)\}\big).           \tag{1}
$$
Each $F_j$ vanishes on units. For any Gaussian prime $\pi$ above the rational prime $p$:
* If $p>r$, $F_j(\pi^a)=0$ for every $a\ge1$.
* For every $p$, $F_j(\pi^a)$ is constant for $a>\max_{1\le m<r}v_\pi(m)$, using maximum 0 for the empty set.

In particular all the functions are periodic modulo a nonzero Gaussian integer. If they are completely additive they are identically zero.

This answers both Gaussian assertions in [Kátai and van Rossum-Wijsmuller, *Additive functions satisfying congruences*, Acta Sci. Math. (Szeged) 56 (1992), 63–72, p.63, (1.2) and the following finite-support conjecture](https://acta.bibl.u-szeged.hu/15330/1/math_056_fasc_001_002_063-072.pdf#page=1). Use the quotient $\mathbb C/\mathbb Z[i]$ for their complex-valued functions and $r=k+1$ in their indexing. [Van Rossum-Wijsmuller (1991), Theorems 1–2, printed p. 256](https://publi.math.unideb.hu/paper/3941/download/10_5486_PMD_1991_38_3-4_10.pdf#page=2) proved the four-input completely additive case for step one and for general nonzero Gaussian step, and the closing paragraph anticipates arbitrary length. [Kátai and van Rossum-Wijsmuller (1992), Theorem 3, printed pp. 71–72](https://acta.bibl.u-szeged.hu/15330/1/math_056_fasc_001_002_063-072.pdf#page=9) prove the six-input step-one case, which also covers shorter tuples by zero padding. These earlier theorems have completely additive inputs. The distinct asymptotic question on printed p. 64 is on the positive rational integers. See [NUMBER-FIELDS.md](NUMBER-FIELDS.md) for the exact extension to rings of integers of higher-degree number fields.

It suffices to prove the theorem for the circle $\mathbb T=\mathbb R/\mathbb Z$. Indeed any nonzero value or difference of values in the countable image-generated group can be detected by a character to $\mathbb T$: map its cyclic subgroup nontrivially, then extend over the other generators one at a time by divisibility of $\mathbb T$. All bounds on the exceptional primes and exponents above are independent of the character.

Put $e(x)=\exp(2\pi i x)$, $\Delta_h f(z)=f(z+h)-f(z)$ and $\Delta=\Delta_1$. Convergence in density will mean convergence in probability on the squares $[-N,N]^2\cap\mathbb Z^2$ as $N\to\infty$, under the usual identification $\mathcal O=\mathbb Z^2$. It is preserved under any fixed affine substitution with nonsingular integral linear part, by injectivity and containment in a square of comparable size. We can fill isolated undefined values arbitrarily in density arguments.

We first derive polynomial behavior of the summands in density. The prime-residue argument is in the spirit of [Tao–Teräväinen, §3, Proposition 3.5](https://arxiv.org/pdf/1708.02610#page=20); the analytic input is Kai's Gowers estimate in number fields. The passage back to exact values uses interpolation along rows, rotation and nonsingular two-variable substitutions, not a Gaussian analogue of a binary Elliott conjecture.

## 2. Transferring Gaussian prime averages

Here are the prime estimates used in the proof. Let $T^z$ be a measure-preserving action of the additive group $\mathcal O$ on a probability space. For bounded measurable functions $|f_j|\le1$ put
$$
 C(d)=\int\prod_{j=0}^{r-1} f_j(T^{jd}x)\,d\mu(x).
$$
Let $E_H=[1,2H]^2\setminus[1,H]^2$ on the integer lattice, and $\mathcal P_H$ its Gaussian prime elements. Write $W=\prod_{p<w}p$ using rational primes. We will use
$$
 |\mathcal P_H|\asymp H^2/\log H,\qquad
 \lim_{w\to\infty}\limsup_{H\to\infty}
 \left|\operatorname{Avg}_{d\in\mathcal P_H} C(d)
       -\operatorname{Avg}_{d\in E_H,\ (d,W)=1} C(d)\right|=0,          \tag{2}
$$
where coprimality is in $\mathcal O$.

### 2.1. The weights and the cutoff

Take $N=2H$, $Y=\exp((\log N)^{1/10})$, and $c_K$ the inverse residue at 1 of the Dedekind zeta function of $K=\mathbb Q(i)$. Let
$$
 \theta_p=|(\mathcal O/p\mathcal O)^\times|/p^2,\qquad
 \nu_y(z)=c_K\prod_{p<y}\frac{\mathbf1_{(z,p)=1}}{\theta_p}.
$$
For $\Lambda_K(z)$ use $\log\mathrm N\mathfrak p$ if $(z)$ is a positive power of a prime ideal $\mathfrak p$, and 0 otherwise. Use the box Gowers norm $U^r$ on $[-N,N]^2$, whose $2^r$-th power averages
$$
 \prod_{\omega\in\{0,1\}^r} \mathcal C^{|\omega|}
       g(x+\omega\cdot h)
$$
over all integer parallelepipeds with vertices in the box; $\mathcal C$ denotes conjugation. By [W. Kai, *Linear patterns of prime elements in number fields*, arXiv:2306.16983v5, Corollary 9.2, p.37](https://arxiv.org/pdf/2306.16983v5#page=37), with $\mathfrak a=\mathcal O$, the standard basis, fixed order $r$, and the convex cutoffs $D=[1,H]^2,[1,2H]^2$,
$$
 \|\mathbf1_D(\Lambda_K-\nu_Y)\|_{U^r}=o(1).
$$
See also [pp.5–7](https://arxiv.org/pdf/2306.16983v5#page=5) for the cutoff range and normalization.

For clarity, the fixed smaller cutoff can be used in place of $Y$ in the iterated limit:
$$
 \lim_{w\to\infty}\limsup_H
       \|\mathbf1_D(\nu_Y-\nu_w)\|_{U^r}=0.                           \tag{3}
$$
To see this, expand the cube product. In any term, restrict all vertices to $D$ and give each vertex either cutoff $Y$ or cutoff $w$; take $H$ large with $Y>w$. At a rational prime $p<Y$ let $S_p$ be the set of vertices whose cutoff exceeds $p$. For a uniformly random cube modulo $p$, let $\gamma_p$ be the probability that some vertex in $S_p$ is not a unit modulo $p$. Then $\gamma_p=O_r(1/p)$ and
$$
 \frac{1-\gamma_p}{\theta_p^{|S_p|}}=1+O_r(1/p^2).
$$
Indeed $1-\theta_p\le 2/p$, and any two distinct vertices are independent uniform modulo $p$, since two distinct binary coefficient rows with initial 1 have a minor $\pm1$.

The fraction of allowed cubes among those restricted to $D$ is $\prod_{p<Y}(1-\gamma_p)$ up to an error smaller than any fixed inverse power of $\log N$. Here are details. Use the two Bonferroni truncations at adjacent orders about $(\log\log N)^2$. For any chosen prime subset up to these orders, its product $b$ is $N^{o(1)}$. The joint bad-event proportion equals the product of the corresponding $\gamma_p$ up to $O_r(b/N)$: this follows from CRT and counting in blocks of side $b$ in the fixed-dimensional polytope of cubes with all vertices in $D$. That polytope has size $\asymp_r N^{2(r+1)}$, is contained in a box of side $O_r(N)$ and its finitely many boundary hyperplanes cost $O_r(bN^{2(r+1)-1})$ lattice points. There are $N^{o(1)}$ truncated terms. In the independent calculation the Bonferroni gap is at most $(\sum_{p<Y}\gamma_p)^l/l!$ at the later order $l$, with $\sum\gamma_p=O_r(\log\log N)$. This proves the asserted accuracy, which absorbs the normalizers $\prod_{p<Y}\theta_p^{-|S_p|}\ll_r(\log N)^{O_r(1)}$.

Thus all terms have the same value up to $O_r(\sum_{p\ge w}p^{-2})+o(1)$: primes below $w$ see every vertex and the remaining normalized factors are uniformly close in product to 1. The common cube-volume fraction and factor $c_K^{2^r}$ are bounded. Alternating signs cancel the shared term, proving (3).

### 2.2. The correlation bound

For any weight $g$ supported on the box we have
$$
 H^{-2}\left|\sum_d g(d) C(d)\right|\ll_r\|g\|_{U^r}.
$$
Indeed by stationarity average the integrand also over a base translate $t\in[-H,H]^2$. Embed into the torus $A=(\mathbb Z/P\mathbb Z)^2$ with $P$ a sufficiently large fixed multiple of $H$ depending on $r$. At each $x$ use arrays $a_j(t)=f_j(T^t x)$ for centered representatives of $A$, multiplying $a_0$ by the base-box indicator; extend $g$ by zero. There is no wrapping on contributing terms, and the normalization changes by only a bounded factor. On $A$,
$$
 \left|\mathbb E_{t,d} g(d)\prod_j a_j(t+jd)\right|\le\|g\|_{U^r(A)} .
$$
For the successive Cauchy–Schwarz steps, eliminate $a_j$ by fixing $t+jd$ and squaring the inner average over $d$. This replaces $g$ by $g(d)\overline{g(d+h)}$ averaged over $h$; other arrays are replaced by bounded products with translates by $(i-j)h$. Repeat, using Cauchy–Schwarz in the previously introduced shifts, to obtain the stated cube average. The group norm is at most the box norm since all contributing group cubes lift without wrapping and the group denominator is larger. This proves the bound.

Apply it to the two box cutoffs and subtract. Thus in averages over $E_H$, $\Lambda_K$ may be replaced by $\nu_w$ with error tending to zero in the order of (2), both against $C$ and against 1. For fixed $w$ the mean of $\nu_w$ tends to $c_K$ by periodicity. Higher powers of prime ideals contribute $o(H^2)$ in total weight: $\mathcal O$ is principal with four units, and for exponents $\ge2$ there are $O(H\log H)$ such elements in the box by counting possible generators of norm $O(H)$ and the possible exponents. Each prime in $E_H$ has weight $2\log H+O(1)$. These facts give (2).

## 3. Polynomial differences in density

Put
$$
 B=\prod_{p\le 2^{r-1}}p,\qquad Q=r!\,B.
$$
We claim
$$
 \Delta_{Qa}^{\,r} F_j(z)\longrightarrow0\quad\text{in density}
       \qquad (a\in\mathcal O,\ 0\le j<r).                             \tag{4}
$$
Take any limiting law of $(F_j(z+t))_{0\le j<r,\ t\in\mathcal O}$ together with all residues of $z$, for $z$ uniform on growing centered squares. Write $X_j(t),Z$ for the limiting coordinates. The law is stationary under translating all indices and $Z$ together. Residues are Haar, in particular independent uniform over pairwise coprime moduli. Such subsequential limits exist by compactness.

Write $R_d(t)=\sum_j X_j(t+jd)$. For each Gaussian prime $\pi$, with $\lambda_\pi=\sum_j F_j(\pi)$, we have
$$
 \Pr(Z+t\equiv0\bmod\pi,\ R_\pi(t)\ne\lambda_\pi)
 \le r/(\mathrm N\pi)^2.                                             \tag{5}
$$
Indeed, when $\pi\mid z+t$ but $\pi^2$ divides none of the $z+t+j\pi$, remove the factor $\pi$ from each term and apply (1) at $(z+t)/\pi$. The omitted classes modulo $\pi^2$ have the indicated total probability. The constraints on the other classes are closed and pass to the limit.

### 3.1. Entropy

For dyadic $H=2^m$ let $Z_m$ be the vector of residues at the primes in $\mathcal P_H$, and $Z_{<m}$ those at earlier blocks. These primes are pairwise nonassociate, also across blocks, since we only took elements in the open first quadrant. They have $H^2\le\mathrm N\pi\le8H^2$. Fix $0<\epsilon<1/2$ and round each circle coordinate to a fixed finite alphabet within $\epsilon/(4r)$; let $Y_m$ be the rounded block at indices $[1,2rH]^2$. With natural-log Shannon entropy, set
$$
 h_m=H^{-2}\mathsf H(Y_m\mid Z_{<m}),\qquad I_m=I(Y_m;Z_m\mid Z_{<m}).
$$
Subadditivity over the four quadrants of $Y_{m+1}$ and stationarity give $h_{m+1}\le h_m-I_m/H^2$, as translation of the conditioning residues is bijective. Thus $\sum_m I_m/H^2<\infty$.

For $\pi\in\mathcal P_H$, mark $u\in[1,H/2]^2$ if the rounded sum for $R_\pi(u)$ has circle distance $>\epsilon/2$ from $\lambda_\pi$. The marks are visible in $Y_m$, and $-u$ are distinct modulo $\pi$ since differences have absolute value $<H$. By (5) the actual probability that $Z\bmod\pi$ is among these marked residues is $O_r(H^{-2})$. For an independent uniform residue it is at least
$$
 \tfrac1{32}\Pr(\|R_\pi(0)-\lambda_\pi\|>\epsilon)
$$
by stationarity, rounding and the norm bounds. Here $\|\cdot\|$ is distance to zero in $\mathbb T$. By independence of the residue coordinates and conditional entropy subadditivity, $I_m$ is at least the sum of $I(Y_m;Z\bmod\pi\mid Z_{<m})$. Each summand, by Pinsker's inequality, is at least twice the square of the positive part of the difference between the displayed lower bound and the actual upper bound. Indeed the conditional mutual information is relative entropy against the joint law retaining $Y_m,Z_{<m}$ but giving the prime residue an independent uniform value.

As $|\mathcal P_H|/H^2\asymp1/m$, Cauchy–Schwarz and summability show that the block average of the displayed probabilities has lower limit zero. Taking arbitrarily small $\epsilon$ gives a subsequence of $H$ on which the block average of $\mathbb E|e(R_\pi(0)-\lambda_\pi)-1|^2$ tends to zero. For any fixed $a$ set
$$
 b(d)=\|e(\Delta_{Qa}R_d(0))-1\|_{L^2}.
$$
By stationarity the average of $b(\pi)^2$ tends to zero on this subsequence. Since $b(d)^2=2-2\Re C(d)$ for $f_j=e(\Delta_{Qa} X_j(0))$ on the stationary space, (2) gives
$$
 \lim_{w\to\infty}\limsup_{H}
 \operatorname{Avg}_{d\in E_H,\ (d,W)=1} b(d)^2=0                     \tag{6}
$$
along the subsequence.

### 3.2. A fixed-step cube

Fix $j$. For any Gaussian integers $c_i$ indexed by the other positions $i\ne j$ and any step $d$, alternating the quantities
$$
 \Delta_{Qa}R_{d+\sum_{i\in S}c_i}\left(-\sum_{i\in S}i c_i\right)
 \qquad (S\subseteq\{0,\ldots,r-1\}\setminus\{j\})
$$
cancels every position $i\ne j$ by toggling membership of $i$. At position $j$ one obtains the product of differences with steps $(j-i)c_i$ based at $jd$, applied to $\Delta_{Qa}X_j$. Thus the phase triangle inequality and stationarity give
$$
 \left\|e\left(\left(\prod_{i\ne j}\Delta_{(j-i)c_i}\right)
                     \Delta_{Qa}X_j(0)\right)-1\right\|_{L^2}
 \le\sum_S b\left(d+\sum_{i\in S}c_i\right).                           \tag{7}
$$

To use the average (6) without losing a factor depending on $W$, take $B\mid W$ and choose $u_i$ independently uniformly among the multiples of $B$ modulo $W$, represented in $[0,W)^2$. Expand $r-1$ factors of $\Delta_{Qa}^{\,r}$ by
$$
 \Delta_{Qa}=\Delta_{(j-i)u_i+Qa}-E_{Qa}\Delta_{(j-i)u_i},
$$
where $E_h$ is translation by $h$. Each term apart from sign and translation is of the form in (7), with
$$
 c_i=u_i+\epsilon_i Qa/(j-i),\qquad \epsilon_i\in\{0,1\}.
$$
For each term separately the $c_i$ are still independent uniform multiples of $B\bmod W$. Given these residues, choose $d\bmod W$ uniformly subject to every $d+\sum_{i\in S}c_i$ being a unit modulo $W$. At primes dividing $B$ this only requires a unit for $d$. At any other prime ideal above a rational prime dividing $W$, the residue field has size $>2^{r-1}$, so the at most $2^{r-1}$ forbidden residues do not exhaust it. These choices are compatible by CRT. Every corner is marginally uniform on the unit group: simultaneous multiplication of $d$ and all $c_i$ by any unit preserves their joint residue law.

Choose $d$ uniformly in $E_H$ with its specified residue. At fixed $w$ all offsets are bounded in terms of $w,r,a$, so each corner averages $b$ as in the uniform coprime average up to $o_{H\to\infty}(1)$ by boundary counting in each residue class. Take expectations in (7), then use (6) and Cauchy–Schwarz. For each expanded term the expected bound tends to zero in the indicated order. The original difference is independent of these choices, and translations do not affect the norms. Summing via the same phase triangle inequality proves $\Delta_{Qa}^{\,r} X_j(0)=0$ almost surely. This argument includes the empty product when $r=1$. Since every limiting law works, (4) follows.

## 4. The complete part

For a fixed input $F=F_j$ choose representatives of the Gaussian primes and put
$$
 A_\pi(v)=F(\pi^{v+1})-F(\pi^v),\qquad v\ge0 .
$$
By coprime additivity $F(\pi z)-F(z)=A_\pi(v_\pi(z))$. Apply (4) with $a=\pi$ at $\pi z$ and with $a=1$ at $z$. It follows that $\Delta_Q^r A_\pi(v_\pi(z))$ is zero in the density limit. In fact it is exactly zero whenever none of the relevant arguments is zero: any pattern of finite exact valuations persists on a residue class of positive density. At $z=\pi^v$ for $v>\max_{1\le m\le r}v_\pi(Qm)$ the next $r$ valuations equal $v_\pi(Qm)$, $1\le m\le r$, independently of $v$. The difference identity therefore forces $A_\pi(v)$ eventually constant. If $\pi\nmid Q$ lies over $p>r$, all those next valuations are zero for any $v\ge1$, so $A_\pi$ is constant from $v=0$ onwards.

Define $U_j$ completely additively by these eventual increments on the prime representatives and by $F_j$ on the units, which already form a homomorphism under $F_j$. By unique factorization
$$
 F_j=U_j+V_j,
$$
where $V_j$ is periodic modulo a nonzero Gaussian integer: its values on powers of each of finitely many exceptional primes stabilize, all other prime-power values vanish, and its unit values are zero. For completely additive inputs $V_j=0$.

Take a positive rational integer $D$ divisible by $Q$ and by all these periods. By (4), $\Delta_D^r U_j$ tends to zero in density. At $Dz$ this difference equals $\Delta^r U_j(z)$ by complete additivity. Hence
$$
 \Delta^r U_j(z)\longrightarrow0\quad\text{in density}.                \tag{8}
$$
By (1), $\sum_j U_j(z+j)$ equals a periodic function off the excluded points. The latter has identically zero $r$-th horizontal difference by (8), since every residue class has positive density. Thus on each line $\operatorname{Im}z=y\ne0$, the sum is polynomial modulo one in $\operatorname{Re}z$ of degree $<r$. Here and below this means a real polynomial reduced modulo one; vanishing differences give such a representation via Newton interpolation.

## 5. Interpolation from rows and rotation

Consider a list $A_0,\ldots,A_{s-1}$ of completely additive functions satisfying (8) with the same fixed exponent $r$, such that
$$
 U(z)=\sum_{j=0}^{s-1} A_j(z+j)
$$
is polynomial of degree $<h$ in $x$ on each line $z=x+iy$ with $y\ne0$, for some fixed $h\ge1$. We prove that $G(z)=\sum_j A_j(z)$ vanishes everywhere on $\mathcal O\setminus\{0\}$.

Let $L=r!$. In density we have
$$
 G(Lz)-\sum_{d=1}^r(-1)^{d+1}\binom rd\sum_j A_j(Lz+jd)
 \ \longrightarrow\ 0,                                               \tag{9}
$$
since the difference is up to sign $\sum_j \Delta_j^r A_j(Lz)$. For $j>0$ these are finite sums of translates of the differences in (8), and the $j=0$ contribution vanishes. Each inner sum on the right is exactly
$$
 G(d)+U((L/d)z)
$$
off the real axis. Since $G(Lz)=G(L)+G(z)$, there is thus an array $P(x,y)$, polynomial modulo one in $x$ of degree $<h$ for each fixed $y$, such that
$$
 G(x+iy)-P(x,y)\to0\quad\text{in density}.
$$
We can set $P(x,0)=0$. Applying this statement after rotation by $i$ yields approximation also by $P(-y,x)-G(i)$, polynomial in $y$ for each fixed $x$. Neither approximation requires any uniform bound on the coefficients.

Put $m=2h-1$. Fix integers $a\ge1$, $b\ge0$. For $0\le u,v\le m$ consider the grid
$$
 Z_{u,v}=\big((a+u)x-by\big)+i\big(bx+(a+v)y\big).
$$
Every linear map here has determinant $(a+u)(a+v)+b^2>0$. Consequently the $h$-th differences in $u$ of the array $G(Z_{u,v})$ tend to zero in density wherever defined within the grid, by the row approximation; the $h$-th differences in $v$ do too, by the column approximation. These conclusions use only finitely many fixed nonsingular substitutions. The diagonal difference of order $m$ at $(0,0)$ therefore tends to zero in density as well. Indeed expand
$$
 (E_u E_v-1)^m=\big((E_u-1)E_v+(E_v-1)\big)^m;
$$
each term has at least $h$ differences in one variable, with all indices inside the grid. But on the diagonal
$$
 G(Z_{t,t})=G(a+t+ib)+G(z).
$$
The difference is a constant, so it is exactly zero. This gives $\Delta_1^m G(a+ib)=0$. To get $\Delta_i^m G(a+ib)=0$, use instead
$$
 Z_{u,v}=\big(ax-(b+u)y\big)+i\big((b+v)x+ay\big),
$$
whose determinants $a^2+(b+u)(b+v)$ are again positive.

Thus $G(a+ib)$ is a single real polynomial $P_0(a,b)$ modulo one for $a\ge1,\ b\ge0$, by tensor-product Newton interpolation from an $m$ by $m$ grid (lift the initial values and extend by the recurrences). For fixed $a,b$ in that region and every positive integer $t$, the polynomial
$$
 P_0(ta,tb)-P_0(t,0)
$$
equals $G(a+ib)$ modulo one by complete additivity. Extrapolating back to $t=0$ by finite differences gives $G(a+ib)=0$. Conjugation now gives the claim for positive real part and negative imaginary part, since $G(z)+G(\bar z)=G(\mathrm N z)=0$. From $i(1-i)=1+i$ we get $G(i)=0$, so rotation covers the remaining points.

## 6. Descent and support

When $s>1$, the vanishing of $G$ allows us to write on nonreal rows
$$
 U(z)=\Delta\left(\sum_{\ell=0}^{s-2}D_\ell(z+\ell)\right),
 \qquad D_\ell=\sum_{j>\ell} A_j.
$$
The $D_\ell$ remain completely additive and satisfy (8), while their shifted sum is polynomial on each such row of degree $<h+1$. Starting with $A_j=U_j$, $s=h=r$ from §4, induction on $s$ proves all complete parts vanish: for $s=1$ this is exactly $G=0$, and in the induction step the tail sums and $G$ determine all coefficients.

It remains to sharpen the finite support of the $V_j=F_j$. For each fixed support prime $\pi$, the contribution of the $\pi$-parts of $z,\ldots,z+r-1$ to (1) is constant as the pattern of their finite exact valuations varies. Indeed realize any such pattern by CRT, with the same fixed patterns at the other finitely many support primes and avoiding the finitely many excluded points. If $\pi$ lies over $p>r$, we may avoid all the roots $-j\bmod\pi$ or arrange that just $z+j$ has any prescribed positive valuation. This forces $F_j(\pi^a)=0$ for every $a\ge1$. At any support prime, once $v_\pi(z+j)>\max_{1\le m<r}v_\pi(m)$, all other valuations are fixed at $v_\pi(\ell-j)$, proving the asserted constancy. This completes the proof.
