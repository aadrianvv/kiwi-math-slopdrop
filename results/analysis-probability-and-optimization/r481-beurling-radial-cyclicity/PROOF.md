# Sharp cyclicity with a strict growth margin for irregular radial weights

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r481.md). This is not peer review or formal verification.

**Priority boundary.** The bounded disk case for p≤2 at the square-root threshold follows from Nikol’skii’s log-concave Hilbert sequence theorem and radial moments, with the Nevanlinna upgrade by a bounded quotient. Earlier multidimensional bounded cases include Shamoyan’s regular product weights and [Amar–Thomas, Theorems 9–10](https://arxiv.org/abs/1702.00729) under stronger monomial moment hypotheses. The new upper theorem uses arbitrary monotone weights with the stated strict growth margin.

Proposed proof, pending independent review.

## 1. Statement and prior scope

Let $\Omega$ be the unit ball or the unit polydisk in $\mathbb C^d$, $1\le d<\infty$. Write $\|z\|$ for its gauge (Euclidean or maximum norm), $t(z)=1-\|z\|$, and $dV$ for volume. Let $\Lambda:(0,1]\to(0,\infty)$ be continuous, nonincreasing and tend to infinity at zero. Use a **fixed** measure $d\mu=e^{-\Lambda(t(z))}dV$ for all finite exponents. Write
$$
 A^p_\Lambda=\operatorname{Hol}(\Omega)\cap L^p(\mu),\quad 0<p<\infty,
 \qquad
 A^{\infty,0}_\Lambda=
 \{F\in\operatorname{Hol}(\Omega): |F(z)|e^{-\Lambda(t(z))}\to0
                     \text{ as }\|z\|\to1\}
$$
with the weighted supremum norm in the latter case. Cyclicity means density of polynomial multiples in the indicated fixed space.

**Theorem.** Each of the following assertions is equivalent to
$$
 \int_0^1\sqrt{\frac{\Lambda(t)}{t}}\,dt=\infty.                      \tag{1}
$$

* For a fixed pair $0<p<q<\infty$, every zero-free $F\in A^q_\Lambda$ is cyclic in $A^p_\Lambda$.
* For a fixed $0\le\alpha<1$, every zero-free holomorphic $F$ with
  $\log |F(z)|\le C+\alpha\Lambda(t(z))$ is cyclic in $A^{\infty,0}_\Lambda$.
* Every bounded zero-free holomorphic function is cyclic in the specified target, either $A^{\infty,0}_\Lambda$ or $A^p_\Lambda$ for any fixed $p>0$.

In the disk the last assertion is also equivalent to cyclicity of every zero-free Nevanlinna-class function belonging to the target. Nothing here asserts cyclicity for all zero-free elements without a margin or other qualification.

The point is uniformity over **all** these monotone continuous radial weights. In particular:

* [F. A. Shamoyan (2009), main theorem, Russian p.1414](https://www.mathnet.ru/rus/smj2060) ([English DOI](https://doi.org/10.1007/s11202-009-0123-3)) proves the finite-exponent gap result in the ball under additional hypotheses. With $\varphi(x)=\Lambda(1/x)$ they include superlogarithmic growth, $C^2$ regularity, $\varphi''/(\varphi')^2\downarrow0$ and existence of a limit for $x\varphi'/\varphi$. The integral there is (1) after substitution. We do not claim the exponent-gap idea or this threshold as new.
* [Shamoyan (2002), Theorem 1](https://www.mathnet.ru/links/61dc1c8df3a628f93fd9b9406ef4d486/sm664_eng.pdf#page=3) treats bounded functions in weighted polydisks with product-coordinate weights and a moment criterion. That is a different weight model from the single radial maximum-norm weight here.
* [Borichev–El-Fallah–Hanine, Theorems 1–2, p.2](https://arxiv.org/pdf/1304.0994#page=2) prove the sharp test for the one-point singular inner function in the disk, and discuss extending Nikolski's restricted-growth cyclicity result to pairs of growth bounds. We take the proportional case with **any fixed factor below one**, by a different method, not a characterization of general pairs or a result on the resolvent method. Their Theorem 1 supplies necessity below.
* Compare [Bergqvist–Limani–Malman, Theorem 1.2 and discussion, pp.3–4 of the preprint](https://arxiv.org/pdf/2503.23987#page=3) for the Nevanlinna-class case under the stronger logarithmic-integral divergence $\int_0^1\Lambda(t)\,dt=\infty$ and weight regularity, and their account of earlier results of Beurling, Nikolski and El-Fallah–Kellay–Seip. For examples cautioning against removal of the exponent gap see [Borichev–Hedenmalm–Volberg, §2](https://arxiv.org/pdf/math/0304318#page=3).

## 2. Reduction to a scalar function of the exponent

Polynomials are dense in each target. Indeed the dilates $F(sz)$, $0<s<1$, are uniformly approximable on the closed domain by their homogeneous Taylor sums and converge to $F$ in the respective topology as $s\uparrow1$. For finite exponents, the integral on any outer shell for $F(sz)$ is bounded by the corresponding integral for $F(z)$: average first over simultaneous rotations and use monotonicity of integral means of a holomorphic function on a disk. For the weighted supremum norm use monotonicity of the weight and the vanishing boundary condition. Polynomial multiplication is continuous, so it suffices to approximate $1$.

First take $p\ge1$ in the finite-exponent case. Fix $F$ as in the first or second assertion and an analytic logarithm $h=\log F$. Choose $L>1$ with $Lp<q$ in the finite case, or $L\alpha<1$ in the supremum case. The curve $s\mapsto F^s=e^{sh}$, $0\le s\le L$, is continuous in the target: use dominated convergence or the uniform boundary margin. For $1\le s\le L$, $F^s$ belongs to the closed span of polynomial multiples of $F$. For finite exponents and $s>1$, approximate $F^{s-1}$ by polynomials in $A^{q/(s-1)}_\Lambda$ and use Hölder to get convergence of the products in $A^{q/s}_\Lambda$, hence in the target. For the supremum norm, multiply $F$ by the dilates of $F^{s-1}$, then approximate each dilate uniformly. Convergence follows from the common weighted boundary bound $C'e^{-(1-L\alpha)\Lambda(t(z))}$.

Let $\ell$ be a continuous linear functional annihilating all polynomial multiples of $F$. In the finite case extend to $L^p(\mu)$ by Hahn–Banach. In the supremum case extend through $G\mapsto e^{-\Lambda}G$ to $C_0(\Omega)$, and represent by a finite complex measure. Define
$$
 H(u)=\ell\left(e^{L\sin^2(u)h}\right)\qquad(u\in\mathbb R).
$$
This is continuous, $2\pi$-periodic and zero on a nonempty interval. We will prove $H=0$ by Fourier approximation, so that $\ell(1)=0$.

## 3. Choosing radii without any doubling hypothesis

Use the profile
$$
 \Psi(t)=
 \begin{cases}
 \Lambda(t)+\log(1/t),&\text{finite exponent},\\
 \Lambda(t),&\text{supremum}.
 \end{cases}
$$
Replacing $\Lambda$ by $\Psi$ leaves (1) unchanged. For all integers $i\ge i_0$ with $i_0$ large choose $t_i$ with $\Psi(t_i)=\lambda_i:=2^i$. The $t_i$ decrease strictly to zero. Set
$$
 d_i=t_i-t_{i+1},\qquad
 \theta_i=\sqrt{\lambda_i t_i},\qquad A_i=a+\sum_{j=i_0}^i\theta_j
$$
with $a\ge 10\theta_{i_0}+1$ and $A_{i_0-1}=a$. Condition (1) says $\sum_i\theta_i=\infty$: decompose $\sqrt{\Psi(t)}$ into dyadic levels, comparable for small $t$ to $\sum_{i:t\le t_i}\sqrt{\lambda_i}$, then integrate against $dt/\sqrt t$.

Call $i$ usable if $d_i\ge e^{-\lambda_i}$; this restriction is needed only for the finite-exponent pointwise estimate and harmless in either case. We claim
$$
 \sum_{i\ {\rm usable}}\sigma_i=\infty,\qquad
 \sigma_i=\frac{\sqrt{\lambda_i d_i}}{A_i}\le1.                      \tag{2}
$$
Unusable terms together contribute at most $\sum_i\sqrt{\lambda_i} e^{-\lambda_i/2}/a<\infty$. For the unrestricted sum, call $i$ a drop if $t_{i+1}\le 3t_i/4$. Between drops the $\theta_i$ increase by a factor at least $\sqrt{3/2}$. If there are infinitely many drops, group consecutive terms up to and including each drop $i$, starting after the preceding drop. The sum of the $\theta$'s in this group is at most $C\theta_i$. The sum over groups of their masses divided by the respective cumulative $A_i$ diverges: otherwise the relative increments would be summable and the cumulative masses bounded, by taking logarithms. But at drops $\sigma_i\ge\theta_i/(2A_i)$. If there are finitely many drops, eventually $A_i\le C\theta_i$ and $\sum_i(1-t_{i+1}/t_i)=\infty$ since $t_i\to0$. This also implies (2).

For real $u$ truncate the functional defining $H$ to $t(z)\ge t_i$, using the extensions in §2. Write the result as $H_i(u)$; these truncated functions are entire and periodic in $u$ by compactness of the region. We have
$$
 \|H-H_i\|_\infty\le C e^{-c\lambda_i}.                               \tag{3}
$$
For the supremum norm use the margin from §2. In the finite case $\mu\{t(z)<t_i\}\le C t_i e^{-\Lambda(t_i)}=C e^{-\lambda_i}$, and the $L^p$ norm there of each $F^s$, $0\le s\le L$, is at most a constant times this mass to the power $1/p-L/q>0$, by Hölder.

## 4. Controlling the logarithm from inside

Set $\delta_i=D A_i\sqrt{t_i/\lambda_i}$ with a large fixed constant $D$. We have $\delta_i\ge D t_i$ and $\delta_i$ decreases to zero. Indeed $\theta_{i+1}\le\sqrt2\theta_i$ and $A_i\ge\theta_i/(1-1/\sqrt2)$ by summing the backwards geometric bound with the initial term. Thus $A_{i+1}/A_i\le\sqrt2$, giving the decrease. For the limit use $A_i\ll\sqrt{\lambda_i}$ and $t_i\to0$.

For **every** sufficiently large $i$,
$$
 \sup_{\|z\|\le 1-2t_i}\Re h(z)\le C\lambda_i.                       \tag{4}
$$
In the supremum case this is immediate. In the finite case apply the submean inequality to $|F|^q$ on a Euclidean ball of radius $t_i$ about $z$. The weight there is at least $e^{-\Lambda(t_i)}$, so
$|F(z)|^q\le C t_i^{-2d}e^{\Lambda(t_i)}\|F\|_{L^q(\mu)}^q$, proving (4).

Let $r_i=1-\delta_i$ and $U_i=\sup_{\|z\|\le r_i}|h(z)|$ for large $i$. We prove
$$
 U_i\le C A_i^2/\delta_i.                                              \tag{5}
$$
Work along any complex line $z=w\zeta$, $\|\zeta\|=1$. On $|w|\le s_i=1-2t_{i+1}$ the analytic function $G=M_i-h(w\zeta)$ has positive real part for $M_i=C_0\lambda_i$ by (4) at $i+1$. By Schwarz–Pick from $r_i$ to $r_{i+1}$,
$$
 |G(r_{i+1})|\le B_i |G(r_i)|,\qquad
 B_i=\frac{s_i+r_{i+1}}{s_i+r_i}\frac{s_i-r_i}{s_i-r_{i+1}} .
$$
Indeed the ratio bound follows from $|G(w)-G(v)|\le b|G(w)+\overline{G(v)}|$ with $b$ the pseudohyperbolic distance, giving factor $(1+b)/(1-b)$. As $D\ge4$, $s_i>r_{i+1}$ and
$$
 B_i\le
 e^{C(\delta_i-\delta_{i+1})}
 \frac{\delta_i}{\delta_{i+1}}
 \left(1+\frac{C'\theta_i}{D A_i}\right).
$$
For the last factor use $2t_{i+1}/\delta_{i+1}=2\theta_{i+1}/(D A_{i+1})$ and $\theta_{i+1}\le\sqrt2\theta_i$. The constants in this bound are independent of $D$. Since $U_{i+1}\le B_i(U_i+2M_i)$, putting $V_i=e^{C\delta_i}\delta_i U_i$ and taking $D$ large gives
$$
 V_{i+1}\le (1+\theta_i/A_i)V_i+C_D A_i\theta_i.
$$
Here $\delta_i\lambda_i=D A_i\theta_i$. Now
$A_i^2-(1+\theta_i/A_i)A_{i-1}^2\ge A_i\theta_i$, so induction gives $V_i\le K A_{i-1}^2$ for $K$ sufficiently large. This proves (5).

## 5. The outer gap and the complex strip

Take a large usable $i$. On the larger disk of radius $s=1-t_i+d_i/2$ along the same line, $\Re h\le C\lambda_i$. For finite exponents use a Euclidean ball of radius $d_i/2$ in the submean estimate: the weight is at least $e^{-\Lambda(t_{i+1})}$, and $\log(1/d_i)\le\lambda_i$. For the supremum case just use $t(z)\ge t_{i+1}$. Thus $G(w)=M-h(w\zeta)$ has positive real part there with $M=C_1\lambda_i$. Put $v=r_i$, $w=1-t_i$. By (5),
$$
 |G(v)|\ll A_i^2/\delta_i,
$$
since $\lambda_i\delta_i=D A_i\theta_i\le D A_i^2$. Schwarz–Pick as in §4 and its squared difference form give
$$
 |G(w)|\ll A_i^2/d_i,\qquad
 |G(w)-G(v)|^2
 \le\frac{4s^2(w-v)^2}{(s^2-w^2)(s^2-v^2)}
                 \Re G(w)\Re G(v)
 \ll \frac{A_i^2}{d_i}\Re G(w).                                     \tag{6}
$$
Indeed $s-w=d_i/2$, $s-v\asymp\delta_i$, $w-v\le\delta_i$.

Write $\sin u=b+ic$ for $|\Im u|\le\sigma_i$, so $|b|\ll1$, $|c|\ll\sigma_i$. Then
$$
 \Re\big((b+ic)^2 h(w\zeta)\big)
 \le C\lambda_i-b^2\Re G(w)+c^2|G(w)|
      +2|bc|\big(|G(v)|+|G(w)-G(v)|\big).
$$
Use (6) to absorb the last difference into $b^2\Re G(w)+O(c^2 A_i^2/d_i)$. The other costs are $O(\lambda_i)$ because
$$
 \sigma_i^2 A_i^2/d_i=\lambda_i,\qquad
 \sigma_i A_i^2/\delta_i=D^{-1}\lambda_i\sqrt{d_i/t_i}\le \lambda_i.
$$
The maximum principle on the line gives the same upper bound throughout the disk $|w|\le1-t_i$. Consequently
$$
 \sup_{|\Im u|\le\sigma_i}|H_i(u)|\le C e^{C\lambda_i}.                 \tag{7}
$$
The estimates used no lower bound on the relative gaps $d_i/t_i$.

## 6. Fourier uniqueness

By shifting Fourier integrals to the two edges of the strip, (7) bounds the Fourier tail past degree $k$ by $C\sigma_i^{-1} e^{C\lambda_i-k\sigma_i}$. For usable indices $\log(1/\sigma_i)\le C+\lambda_i/2$ since $A_i\ll\sqrt{\lambda_i}$. Hence by (3) we have trigonometric polynomial approximations to $H$ of degrees
$$
 k_i=\lceil C_2\lambda_i/\sigma_i\rceil
$$
with errors $O(e^{-c\lambda_i})$ for fixed sufficiently large $C_2$. Thus $\sum_{i\ {\rm usable}}\lambda_i/k_i=\infty$.

Here is the interval uniqueness argument, allowing **nonmonotone** $k_i$. Translate $H$ so that in one period it is supported in $[-\pi+\eta,\pi-\eta]$ for some $\eta>0$. Set $T(z)=\int_{-\pi}^{\pi}H(u)e^{-izu}du$. For large $x>0$ put $E(x)=\max(\{0\}\cup\{\lambda_i:3k_i\le x,\ i\ {\rm usable}\})$. We have $E(x)\ll x$ and
$$
 \int_1^\infty E(x)\frac{dx}{x^2}=\infty:
$$
the dyadic $\lambda_i$ summed over the same indices are at most twice their maximum, so use termwise integration. At integers $m>x/2$ the approximations give $|T(m)|\ll e^{-cE(x)}$.

To pass to $T(x)$, take a cutoff equal to the indicator of $[-\pi+\eta/2,\pi-\eta/2]$ convolved with $l=\lfloor\gamma x\rfloor$ normalized intervals $[-\eta/(4l),\eta/(4l)]$. This is one on the support and vanishes near the endpoints. Multiply the cutoff by $e^{-ixu}$ and expand in modes $e^{-imu}$. Its coefficients are bounded by $C\min(1,4l/(\eta |x-m|))^l$, so the sum for $|x-m|\ge x/2$ is $O(e^{-c' x})$ for sufficiently small fixed $\gamma>0$, by summing inverse powers. Pair the absolutely convergent series with $H$. We get
$$
 |T(x)|\ll x e^{-cE(x)}+e^{-c'x}.
$$
Thus the negative logarithmic integral with weight $(1+x^2)^{-1}$ diverges. But $e^{i\pi z}T(z)$ is bounded analytic in the upper half-plane. Unless identically zero, its negative log part on the real line is integrable against this weight, by mapping the disk center to a nonzero-value point and applying Jensen's formula and Fatou's lemma. Hence $T=0$, so $H=0$ and $\ell(1)=0$. Hahn–Banach proves cyclicity.

## 7. Remaining cases and necessity

For $p<1$ take an integer $m$ with $mp\ge1$. Then $F^{1/m}\in A^{mq}_\Lambda$ is cyclic in $A^{mp}_\Lambda$ by the preceding result. Raise polynomial approximations $P_j F^{1/m}\to1$ to the $m$th power. Factoring the difference of powers and using Hölder on the $p$th powers shows $P_j^m F\to1$ in $A^p_\Lambda$.

The bounded-function assertion follows immediately. In the disk any zero-free Nevanlinna-class $F$ can be written $g/h_0$ with $g,h_0$ bounded and zero-free, by the harmonic majorant of $\log^+|F|$. If $F$ belongs to the target, $g=F h_0$ belongs to its closed polynomial span: multiply by bounded dilates of $h_0$ and then by uniform polynomial approximants, using the integrable or vanishing weighted tail of $F$. Cyclicity of $g$ gives the stated consequence.

Finally suppose (1) fails. Use $S(z)=\exp(-(1+z_1)/(1-z_1))$. Restriction to the first coordinate disk is continuous from $A^{\infty,0}_\Lambda$ into the same one-variable space. From $A^p_\Lambda$ it is continuous into the one-variable $A^{\infty,0}_{\Lambda_*}$ with
$$
 \Lambda_*(t)=1+\Lambda(t/2)/p+(1+2d/p)\log(2/t).
$$
Indeed use the submean inequality in a Euclidean ball of radius $t/2$; the extra logarithm gives boundary vanishing. The integral (1) is finite also for $\Lambda_*$. By [Borichev–El-Fallah–Hanine, Theorem 1](https://arxiv.org/pdf/1304.0994#page=2), the restricted $S$ cannot have polynomial multiples approaching $1$ in either of these disk supremum spaces. Thus this bounded zero-free function disproves each cyclicity assertion in the convergent case.
