# Exactly which mixed-smoothness jets force local Lipschitz continuity?

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r305.md)

## 1. Dichotomy

For a list of positive integers $a_1,\ldots,a_d$, let

$$
 A=\left\{\alpha\in\mathbb N_0^d:\ \sum_j\alpha_j/a_j=1\right\},
 \qquad J f=(\partial^\alpha f)_{\alpha\in A}.
$$

Work on $Q=(0,1)^d$ and let $f$ have $n\ge1$ real components. A finite Borel function $G$ on the jet space is $a$-quasiconvex if

$$
 G(z)\le\int_Q G(z+J\varphi)\qquad
 (\varphi\in C_c^\infty(Q;\mathbb R^n),\ z\in(\mathbb R^n)^A).
\tag{1}
$$

**Theorem.** Every locally bounded $a$-quasiconvex function is locally Lipschitz if and only if

$$
 \boxed{\quad \gcd(a_i,a_j)>1\ \Longrightarrow\
 \nu_2(a_i)=\nu_2(a_j)\quad\text{for all }i,j .\quad}
\tag{2}
$$

Here $\nu_2$ is the exponent of $2$ in a positive integer. If (2) fails there are continuous, even, nonnegative $a$-quasiconvex integrands of quadratic upper growth, bounded below by the squared Euclidean norm, that are **not** locally Lipschitz at zero. In fact for some coordinate direction $e$ and some $\gamma>0$ one has

$$
 G(0)=0,\qquad G(te)\ge c\,t(\log(1/t))^\gamma
 \quad\text{for all sufficiently small }t>0.
\tag{3}
$$

For the scalar triple $(f_{xxxx},f_{xxy},f_{yy})$ one may take $e$ to be the middle direction and $\gamma=1/53$. No optimal exponent is claimed. The [companion continuity and relaxation result](PROOF.md) holds in both cases of the dichotomy.

This treats the integrand regularity issue in [Prosinski, Section 6.1, pp. 33–34](https://arxiv.org/pdf/2102.03930#page=33). See also the discussion in [Kristensen, Prosinski and Strong, pp. 2 and 8–9](https://arxiv.org/pdf/2610.15844#page=2). The counterexamples satisfy the **full test inequality**, not only its quadratic linearization. We use only the cell formula property [Prosinski, Lemma 3.10](https://arxiv.org/pdf/2102.03930#page=15) for continuous data; the entropy estimate below does not assume any regularity of cell envelopes.

## 2. Positive cases

Under (2), all even orders have the same $2$-adic valuation, and the least common multiples of the even and odd groups are coprime (ignore empty groups). Every index in $A$ is supported entirely in one of the groups: the two nonnegative partial sums defining the weighted degree have coprime possible denominators and add to one, so are integers. Within each group, multiplying by its least common multiple shows all ordinary orders $|\alpha|=\sum_j\alpha_j$ have the same parity, since all the multiplying ratios are odd.

For completeness mollify $G$ in its jet variables; this preserves (1) by Fubini. For each smooth mollification $H$, a point $z$, an output vector $v$ and a frequency $\xi\in\mathbb R^d$, put $w_\alpha=\mathrm i^{|\alpha|}\xi^\alpha v$. Then

$$
 D^2H(z)[\operatorname{Re}w,\operatorname{Re}w]
 +D^2H(z)[\operatorname{Im}w,\operatorname{Im}w]\ge0 .
$$

Indeed differentiate (1) twice at zero amplitude and use separately the real and imaginary parts of $N^{-1}\chi(x)v\exp(\mathrm i\sum_j N^{1/a_j}\xi_jx_j)$ with fixed nonzero $\chi\in C_c^\infty(Q)$ real. Add and let $N\to\infty$; all terms differentiating the cutoff vanish. Restrict $\xi$ to one group. Only the corresponding block of the jet remains, and up to a common phase it is real. Its vectors span that block by independence of monomials, including the fixed signs. Thus $H$ is convex along a fixed basis of directions. Local boundedness gives uniform interior Lipschitz estimates in that basis by one-dimensional convexity.

Consequently $G$ equals a locally Lipschitz representative $G_*$ almost everywhere. Here are details that rule out exceptional values. In (1) use a small multiple of a smooth bump supported on the closure of an interior ball and positive inside, times a vector polynomial of degree at most $\max|\alpha|$ with coefficients uniformly distributed in a cube. At each point of the ball the map to the resulting jet is surjective, since multiplication by the bump acts invertibly on full Taylor jets there. By Fubini the integrand on the ball may a.e. be evaluated using $G_*$ for almost all choices; outside the ball the inequality cancels. Sending the amplitude to zero gives $G(z)\le G_*(z)$ everywhere. Conversely take $z_k\to z$ from the equality set. A cutoff times the polynomial with terms $(z-z_k)_\alpha x^\alpha/\alpha!$ gives a jet equal to $z-z_k$ on a fixed interior ball, and uniformly $O(|z-z_k|)$ on $Q$, since the indices in $A$ are pairwise incomparable coordinatewise. Apply (1) at $z_k$ using the upper bound $G_*$ off that ball and take limits to get $G(z)\ge G_*(z)$.

## 3. Reduction of the negative cases

If (2) fails, relabel a bad pair as $a_1,a_2$ with $\nu_2(a_1)<\nu_2(a_2)$, and put $g=\gcd(a_1,a_2)>1$. It suffices to construct the example for the scalar full two-variable jet. In higher dimensions apply it to the indicated two-variable subjet of the first component and add $|z|^2$ on the whole jet. Inequality (1) follows by Fubini on slices and by convexity for the added term.

In those two variables distinguish the coordinate

$$
 \alpha=(a_1/g,(g-1)a_2/g).
$$

Its ordinary order is odd, while $\beta=(0,a_2)$ has even order. Write $Y=U_\alpha$ for this component of a real vector $U$. On the probability torus $\mathbb T^2$ consider fields $U=z+Jf$, $f$ smooth and periodic. The following estimate is the main step. Put

$$
 M=|U|,\quad \mu=\int M>0,\quad
 \mathcal H=\int M\log(M/\mu).
$$

At zeros, products with the logarithm are interpreted by continuity.

**Entropy lemma.** There is $D>0$ depending only on the pair such that for $0<\epsilon<1/2$,

$$
 \left|\int Y\log(M/\mu)\right|
 \le C\epsilon\mathcal H+C\epsilon^{-D}\mu .
\tag{4}
$$

To see how this gives the theorem, take

$$
 F(U)=|U|+|U|^2+|Y|\log^+(1/|U|),\qquad F(0)=0 ,
$$

where $\log^+v=\max(\log v,0)$. Let $G=QF$ be the infimum of $\int_Q F(z+J\varphi)$ over smooth compactly supported scalar tests. This is $a$-quasiconvex by the cited cell formula, even by negating the tests, and $|z|^2\le G(z)\le F(z)$ by averaging. It is continuous: near-minimizers at bounded $z$ have uniformly bounded $L^2$ jet norms, so translating $z$ by $h$ changes their energies by $o(1)$ uniformly, using Cauchy–Schwarz for the squared norm and uniform continuity for the compactly supported logarithmic term. Compare infima both ways.

Take $z=t e_\alpha$, $t>0$ small. Periodically extend the test, so $\int Y=t$. Put $B=\int F(U)$. If $B\ge\sqrt t$ the desired lower bound is automatic. Otherwise $\mu\le B<\sqrt t$, so $L=\log(1/\mu)\ge\frac12\log(1/t)$. We have $\mathcal H\le B+\mu L$ and $|\int Y\log M|\le B$. By (4),

$$
 tL\le B+C\epsilon(B+\mu L)+C\epsilon^{-D}\mu .
$$

Choosing $\epsilon=L^{-1/(D+1)}$ proves (3) with exponent $1/(D+1)$, uniformly in the test. It remains to prove (4).

## 4. Positive smoothing and a Fourier estimate

Write $w_j=\max(a_1,a_2)/a_j$, $w_*=\max w_j$, $q=w_1+w_2$, $\delta_s x=(s^{w_j}x_j)_j$, and let $d(x)$ be the unique $s>0$ such that $|\delta_{1/s}x|=1$, with $d(0)=0$. This gauge is smooth away from zero and comparable to $\max_j |x_j|^{1/w_j}$; in particular it satisfies a triangle inequality up to a fixed factor. It scales linearly under $\delta_s$. In this section kernels before periodization live on $\mathbb R^2$. Define

$$
 \rho(\xi)=\int_{\mathbb R^2}(1-\cos(2\pi x\cdot\xi))d(x)^{-q-1}\,dx,\qquad
 \widehat P_t=e^{-t\rho}.
$$

These form a positive probability convolution semigroup satisfying

$$
 P_t(x)\asymp t^{-q}(1+d(x)/t)^{-q-1}.
\tag{5}
$$

We also use the following kernel estimate. Fix an integer $m>q+1$. If $b$ is a smooth degree-zero multiplier under $\delta_s$, of $C^m$ norm at most $K$ on $1/2\le d\le2$, and $d(z)\le 2^J t$ with $J\ge0$, then the inverse transform of

$$
 b(\xi)(e^{2\pi \mathrm i z\cdot\xi-t\rho(\xi)/2}-e^{-3t\rho(\xi)/2})
\tag{6}
$$

has absolute value at most $C K\,2^{Jm w_*}P_{3t/2}$. The symbol is set to zero at zero.

Here are proofs. The integral for $\rho$ converges since $|x|\le C d(x)$ near zero and gauge balls of radius $s$ have volume proportional to $s^q$. Dilation gives degree one and $\rho\asymp d$ by positivity. It is smooth off zero: near $x=0$ the cosine difference and its frequency derivatives vanish at least quadratically in $x$; at infinity use a smooth cutoff, then repeated integration by parts in a coordinate with nonzero frequency, each spatial derivative gaining at least one gauge power.

By scaling it suffices to estimate kernels at $t=1$. For $e^{-\rho}$ subtract a smooth compact cutoff equal to one near zero. For this difference and for (6), the symbols on low annuli $d(\xi)\asymp s\le1$ after rescaling by $\delta_s$ have $C^m$ bounds $O(s)$, multiplied in (6) by $K\,2^{Jm w_*}$. Indeed $|z|\le C2^{Jw_*}$, and the exponential difference vanishes to first order in the scale. The high annuli decay faster than every scale power, with the same extra factor. A smooth dyadic partition and $m$ integrations by parts therefore give low-annulus kernel bounds $C s^{q+1}(1+|\delta_s x|)^{-m}$ up to the extra factor. Since $|\delta_s x|\ge s d(x)$ when $s d(x)\ge1$, the sum is $O((1+d(x))^{-q-1})$. This proves the needed upper bounds.

Truncation of the symmetric density $d(x)^{-q-1}$ away from zero gives a finite measure $\nu$, and the corresponding characteristic function is that of $e^{-\nu(\mathbb R^2)}\sum_{k\ge0}\nu^{*k}/k!$. Passage to the limit by continuity at zero and Fourier inversion give positivity and unit mass. For a lower bound split off the finite density $v=(1+d)^{-q-1}$, leaving a probability law $\pi$ for the remaining exponent. The single-jump term gives $P_1\ge e^{-\int v}\pi*v\gtrsim v$ by restricting $\pi$ to a compact set of positive mass. This proves (5) and the stated majorization in (6).

In the rest of the proof convolve periodic functions with these Euclidean kernels, equivalently their periodizations. When $z$ is a displacement integrated against $P_t(z)\,dz$, it ranges over $\mathbb R^2$.

## 5. Angular and radial costs

Put $U_t=P_t*U$, $M_t=P_t*M>0$, $b_t=U_t/M_t$, $a_t=(b_t)_\alpha$, and $Y_t=(U_t)_\alpha$. We have $|b_t|\le1$. Use dyadic $t=2^k$, $k\in\mathbb Z$. Write

$$
 E_t=\int M_t\log(M_t/\mu),\qquad
 B_t=\int M_t|b_t|^2,\qquad
 D(r\,|\,s)=r\log(r/s)-r+s .
$$

Here the two-argument notation $D(r\,|\,s)$ denotes relative entropy, not the numerical exponent in (4). For $u>t$, averaging with $P_{u-t}$ and integrating in $x$ gives the identities

$$
\begin{aligned}
 \iint P_{u-t}(z)\,D(M_t(x+z)\,|\,M_u(x))\,dz\,dx &= E_t-E_u,\\
 \iint P_{u-t}(z) M_t(x+z)|b_t(x+z)-b_u(x)|^2\,dz\,dx &= B_t-B_u .
\end{aligned}
\tag{7}
$$

These follow by expanding and using the semigroup law. In particular $0\le E_t\le\mathcal H$, $0\le B_t\le\mu$.

At one step denote by primes the child at $(x+z,t)$ and by unprimed letters the parent at $(x,2t)$; thus $s'=M_t(x+z)$, $s=M_{2t}(x)$, $a'=a_t(x+z)$, $a=a_{2t}(x)$. Use $\langle\cdot\rangle_t$ for integration in $x,z$ with $dx\,P_t(z)\,dz$. By (7), the sums over all steps of $\langle D(s'|s)\rangle_t$ and $\langle s'|a'-a|^2\rangle_t$ are bounded respectively by $\mathcal H$ and $\mu$.

We need a tail version of the first bound. On $2^jt\le d(z)<2^{j+1}t$, $j\ge0$, (5) gives $P_t(z)\le C2^{-j}P_{u-t}(z)$, $u=2^{j+1}t$. The integral of $D(s'|s)$ with this latter probability kernel over **all** displacements and $x$ is

$$
 E_t-E_u+\int D(M_u\,|\,M_{2t}).
$$

By (5), $M_u/M_{2t}\le C 2^j$. Hence the last term is at most $C(1+j)\|\sqrt{M_u}-\sqrt{M_{2t}}\|_2^2$, by the scalar bound $D(r|s)\le C(1+\log^+(r/s))(\sqrt r-\sqrt s)^2$. Also,

$$
 \|\sqrt{M_t}-\sqrt{M_{2t}}\|_2^2
 \le C(E_{t/2}-E_{2t}).
$$

Indeed average the first argument of $(\sqrt r-\sqrt s)^2$ by Jensen using $P_{t/2}*M_{t/2}$, dominate $P_{t/2}\le C P_{3t/2}$ by (5), and use $(\sqrt r-\sqrt s)^2\le D(r|s)$ and (7). Thus telescoping the square roots over $j$ dyadic intervals, Cauchy–Schwarz and summation in $t$ give

$$
 \sum_t\langle \mathbf 1_{\{2^jt\le d(z)<2^{j+1}t\}}D(s'|s)\rangle_t
 \le C 2^{-j}(1+j)^3\mathcal H .
\tag{8}
$$

Indeed $E_t-E_u$ sums to at most $(j+1)\mathcal H$ and the squared difference across $j$ steps sums to at most $Cj^2\mathcal H$.

## 6. Radial changes away from the real directions

For $0<\eta<1/2$, we claim

$$
 \sum_t\langle \mathbf 1_{\{|a|\ge\eta,\ d(z)\le 2^Jt\}}D(s'|s)\rangle_t
 \le C\eta^{-2r_0(m+1)} 2^{2Jm w_*}\mu ,
\tag{9}
$$

where $r_0=1$ if both orders are even and $r_0=2$ otherwise. This is the use of the differential constraint.

For $\xi\ne0$, let $p(\xi)=((2\pi\mathrm i\xi)^\gamma)_{\gamma\in A}$ denote the scalar jet symbol and $\Pi(\xi)$ the Hermitian orthogonal projection onto the complement of the complex line spanned by $p(\xi)$. These projections are smooth off zero and homogeneous of degree zero, since pure powers occur and the entries scale together. For any **real** $b$ with $|b|\le1$, $|b_\alpha|\ge\eta$, we have

$$
 |\Pi(\xi)b|\ge c\eta^{r_0}.
\tag{10}
$$

To check this, normalize $d(\xi)=1$. On this compact set $|p|$ is bounded above and below. Let $c_0 p$ be the closest point on the complex line, so $|c_0|\le C$. Unless the error is already at least $\eta/2$, $|\operatorname{Re}(c_0 p_\alpha)|\ge\eta/2$. As $p_\alpha$ is purely imaginary, $|\operatorname{Im}c_0|\,|p_\alpha|\ge\eta/2$. The even entry $p_\beta$ satisfies $|p_\beta|\ge c |p_\alpha|^{g/(g-1)}\ge c'|p_\alpha|^2$ by the choice of $\alpha$. Thus the imaginary part there has magnitude at least $c\eta^2$. When both endpoints are even, use instead the larger of the two pure entries, bounded below uniformly, giving $c\eta$. This proves (10).

Fix the parent $(x,2t)$ and freeze $b=b_{2t}(x)$ with $|a|\ge\eta$. For all nonzero lattice frequencies the Fourier coefficient of $U$ is in the complex line just described, so

$$
 \widehat M(\xi)=
 -\frac{(\Pi(\xi)b)^*}{|\Pi(\xi)b|^2}\,
 \widehat{(U-b M)}(\xi).
$$

The row multiplier has annular $C^m$ norm at most $C\eta^{-r_0(m+1)}$ by (10), since the derivatives of order $k$ of $v^*/|v|^2$ have size $O(|v|^{-1-k})$. The constant frequency is killed by the difference in (6). Consequently, for $d(z)\le 2^J t$, applying (6) to $U_{t/2}-bM_{t/2}$ yields

$$
 |s'-s|\le C\eta^{-r_0(m+1)}2^{Jm w_*}\,
 P_{3t/2}*\big(M_{t/2}|b_{t/2}-b|\big)(x).
$$

By Cauchy–Schwarz the square of this convolution is at most $s$ times the same average with the angular difference squared. Use $D(s'|s)\le(s'-s)^2/s$, integrate in $x,z$ and then sum; the angular averages give $\sum_t(B_{t/2}-B_{2t})\le2\mu$ by (7). This proves (9).

## 7. Entropy summation

Write $\mathcal I_t=\int Y_t\log(M_t/\mu)$. The exact identity

$$
 \mathcal I_t-\mathcal I_{2t}=
 \left\langle a\,D(s'|s)+(a'-a)s'\log(s'/s)\right\rangle_t
\tag{11}
$$

follows by averaging in the child variables. The second term costs at most $C\sqrt{\mu\mathcal H}$ after summing absolute values. In fact

$$
 s' \log^2(s'/s)\le C(1+\log^+(s'/s))D(s'|s).
$$

By (5), $s'/s\le C(1+d(z)/t)^{q+1}$, by comparing the two translated convolution kernels pointwise. Therefore (7)–(8) bound the sum of the averages of $s'\log^2(s'/s)$ by $C\mathcal H$. Cauchy–Schwarz and the angular bound following (7) give the asserted cost.

For the first term in (11), take $\eta=\epsilon$ and $J=\lceil 2\log_2(1/\epsilon)\rceil$. Where $|a|<\eta$ the sum costs at most $\epsilon\mathcal H$. On $d(z)>2^Jt$ use (8), whose tail is $O(2^{-J}(1+J)^3\mathcal H)=O(\epsilon\mathcal H)$. In the remaining region (9) gives $C\epsilon^{-D}\mu$ with

$$
 D=2r_0(m+1)+4m w_* .
$$

Since $\sqrt{\mu\mathcal H}\le C(\epsilon\mathcal H+\epsilon^{-1}\mu)$, this proves (4) upon telescoping: $\mathcal I_t\to0$ at infinity by convergence to the means, and $\mathcal I_t\to\int Y\log(M/\mu)$ at zero by uniform convergence and $|Y_t|\le M_t$. For the pair $4,2$, we have $q=3$, $m=5$ is allowed, $w_*=2$ and $r_0=1$, so $D=52$. This completes the proof.
