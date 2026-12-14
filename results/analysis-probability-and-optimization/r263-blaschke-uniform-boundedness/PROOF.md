# Uniform boundedness on interpolating Blaschke products

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r263.md)

This proves the same conclusion with fewer tests than in the [ordinary Blaschke and inner-function questions](ORDINARY.md), which have a shorter direct proof. The argument below is independent of that proof.

**Theorem.** If $\mathcal L\subset (H^\infty(\mathbb D))^*$ is pointwise bounded on the interpolating Blaschke products, then $\sup_{\Lambda\in\mathcal L}\|\Lambda\|<\infty$.

This gives both thickness and weak-star thickness asked about in [Nygaard, *Boundedness and surjectivity in Banach spaces*, Question 6.3](https://arxiv.org/pdf/math/0009034#page=13): the theorem is for the full norm dual, so in particular applies to the canonical predual (see [Nygaard, Theorems 2.2 and 2.4](https://arxiv.org/pdf/math/0009034#page=6)). It suffices to test nonconstant interpolating Blaschke products. Unimodular factors are immaterial by linearity.

We use two classical ingredients: the near-pair separation idea of [Marshall–Stray, pp. 494–495](https://msp.org/pjm/1996/173-2/pjm-v173-n2-p11-p.pdf#page=5), and an auxiliary factorization in [Garnett–Nicolau, pp. 503–509](https://mat.uab.cat/~artur/data/interpoaltingblaschkeproductsgenerateH.pdf#page=3). Neither density of the linear span nor approximation by individual interpolating products suffices by itself, because the functional norms might grow arbitrarily fast. We will transfer a *power saving* on those norms. In particular we do not treat a finite product of interpolating Blaschke products as necessarily interpolating.

A separate [preprint by Xuecuibao Xu](https://clopen.solutions/submissions/a-complete-solution-of-the-approximation-problem-of-p-w-jones-and-j-b-garnett-for-interpolating-blaschke-products/v3/) addresses uniform approximation by interpolating Blaschke products. Approximation and pointwise testing of a family of functionals with potentially unbounded norms are different questions; we do not use that preprint.

## 1. A reconstruction lemma

Fix a sequence of bounded linear functionals $\Lambda_j$ of norms $M_j\ge1$. Call $f\in H^\infty$ controlled if for some $A<\infty$ and $\eta>0$,
$$
 |\Lambda_j(f)|\le A M_j^{1-\eta}\qquad\text{for every }j .
$$
For a set of functions, uniform control means that $A,\eta$ can be taken common to the set.

For an inner function $I$, use boundary values in $L^\infty$ of the circle to define
$$
 E_I=\{h\in H^\infty:\widetilde h=I\overline h\in H^\infty\},\quad
 U_I=\{h\in E_I:\|h\|_\infty<1\},\quad
 \Psi_I(h)=\frac{I+h}{1+\widetilde h}.
$$
Here $E_I$ is a closed complex subspace, the tilde operation is a conjugate-linear isometric involution on it, and $\Psi_I$ is norm-continuous on $U_I$ with inner values, since $I+h=I\overline{(1+\widetilde h)}$ on the circle. Every inner divisor of $I$, including $1$ and $I$ itself, belongs to $E_I$.

**Lemma.** Let $I_1,\ldots,I_k$ be inner functions, $k\ge1$, and $G\in H^\infty$ fixed. Suppose that on a nonempty open subset of $\prod_i U_{I_i}$ every function
$$
 G\prod_{i=1}^k\Psi_{I_i}(h_i)
$$
is controlled, with the constants allowed to depend on the parameter tuple. Then
$$
 G\prod_{i=1}^k d_i,\qquad d_i\ \text{any inner divisor of }I_i,
 \tag{1}
$$
are uniformly controlled.

*Proof.* The open patch is Baire. It is covered by the relatively closed sets for $N\in\mathbb N$ given by
$$
 \left|\Lambda_j\left(G\prod_i\Psi_{I_i}(h_i)\right)\right|
 \le N M_j^{1-1/N}\quad\text{for every }j.
$$
Thus one such bound holds on a product of open balls about a tuple $(h_i^0)_i$. Put $q=\max_i\|h_i^0\|_\infty<1$. Choose $R>1$ with $Rq<1$. For sufficiently small fixed $t>0$, $\rho>0$, the choices
$$
 h_i=\overline s\, h_i^0+t e^{i\theta_i} d_i,\quad |s-1|\le\rho
$$
lie in those balls for all divisors and phases, with $1+\rho<R$ and $(1+\rho)q+t<1$. In the quotient defining $\Psi_{I_i}(h_i)$, the reciprocal denominator has a norm-convergent expansion in nonpositive frequencies in $\theta_i$, with constant term $(1+s\widetilde h_i^0)^{-1}$, where the tilde for index $i$ uses $I_i$. The numerator is $I_i+\overline s h_i^0+t e^{i\theta_i}d_i$. Taking the joint Fourier coefficient of index $(1,\ldots,1)$ gives
$$
 |F_j(s)|\le Nt^{-k} M_j^{1-1/N}\quad (|s-1|\le\rho),\qquad
 F_j(s)=\Lambda_j\left(G\prod_i\frac{d_i}{1+s\widetilde h_i^0}\right).
$$
These are holomorphic on a neighborhood of $|s|\le R$, bounded there by $\|G\|_\infty(1-Rq)^{-k}M_j$. Map $|s|<R$ onto the unit disk by $u=R(s-1)/(R^2-s)$. A small fixed disk $|u|\le r<1/R$ maps back inside $|s-1|\le\rho$, and $s=0$ corresponds to $u=-1/R$. Apply Hadamard's three-circles theorem to $F_j$ in the $u$ variable with radii $r,1/R,(1+1/R)/2$. It gives $|F_j(0)|\le C M_j^{1-\eta}$ in the original $s$ variable, with some $\eta>0$ independent of the divisors and $j$. This proves (1).

## 2. Interpolating and Carleson–Newman products

Use pseudohyperbolic distance $d(z,a)=|(z-a)/(1-\overline a z)|$. We use the standard [Carleson interpolation criteria](https://mat.uab.cat/~artur/data/interpoaltingblaschkeproductsgenerateH.pdf#page=2): a Blaschke product with zeros $a$ is interpolating if and only if the zeros are pairwise uniformly separated and
$$
 K=\sup_{z\in\mathbb D}\sum_a (1-d(z,a)^2)<\infty.
 \tag{2}
$$
Equivalently $\inf_a\prod_{a'\ne a}d(a,a')>0$ for a simple zero sequence. In (2) we use the reproducing-kernel test for the usual Carleson measure of the zeros: the summands are $(1-|z|^2)(1-|a|^2)/|1-\overline a z|^2$. This test also follows directly from the box condition by dyadic annuli, and conversely by testing at the center of the top of a box.

Say **CN** for a finite product of interpolating Blaschke products, allowing a unimodular constant. These are precisely the Blaschke products satisfying (2), with multiplicities included. Indeed under (2) the number of zeros in every disk of $d$-radius $1/2$ is uniformly bounded, so finite greedy coloring separates the sequence into uniformly separated subsequences. Also (2) persists when the zeros are moved by uniformly bounded hyperbolic distances: if $d(a,a')\le r<1$, then
$$
 1-d(z,a')^2\le \frac{1+r}{1-r}\,(1-d(z,a)^2)
$$
by the pseudohyperbolic triangle inequality.

**Relative openness.** Any inner function sufficiently norm-close to a CN product $P$ is CN. To see this for nonconstant $P$, let $L\ge1$ bound the number of its zeros in each disk of $d$-radius $1/2$. Choose $r<1/(8(L+1))$. Each connected component of the union of open $d$-disks of radius $r$ about the zeros contains at most $L$ centers, counted with multiplicity. Otherwise a connected collection of $L+1$ centers would fit in a disk of radius $2r(L+1)<1/2$ via chains of overlaps. These components are therefore relatively compact. Outside the union,
$$
 |P|\ge c>0
$$
by (2) and $-\log x\le C_r(1-x^2)$ for $r\le x\le1$. If $\|Q-P\|_\infty<c/2$ and $Q$ is inner, then $|Q|\ge c/2$ outside, and each component contains the same number of zeros of $Q$ as of $P$ by Rouché's theorem (or deform linearly without boundary zeros). Thus the zeros can be paired within bounded hyperbolic distance, giving (2) for $Q$. Its zero-free inner factor has modulus at least $c/2$ outside the components and hence throughout by the minimum principle, so it is constant. This proves the assertion. The constant case follows by the same lower-bound argument.

## 3. Power savings for all CN products

Suppose from now on that every nonconstant interpolating Blaschke product is a pointwise bounded test for the $\Lambda_j$. In particular each such product is controlled. Constants are controlled as well: apply §1 to $I_1=z$, $G=1$ and a small parameter neighborhood of zero, on which $\Psi_z(h)$ is inner and close enough to $z$ to have exactly one simple zero and no singular factor by the preceding disk argument (or Rouché and a lower bound near the circle). Use divisor $1$.

We claim by induction that each product of $m$ interpolating factors is controlled. It remains to reduce the first two nonconstant factors $A,B$ to one on a nonempty open patch, keeping the remaining factors fixed. This is the near-pair argument of Marshall–Stray adapted to the reconstruction lemma.

Choose $0<\sigma<1$ smaller than both interpolation product constants $\inf_a\prod_{a'\ne a}d(a,a')$, so within each of the two sequences distances are at least $\sigma$. Fix
$$
 0<r<\sigma/8,\qquad t=\sigma r/8,\qquad \gamma=t/4 .
$$
Call an $A$-zero matched if there is a $B$-zero at distance less than $\gamma$. The matching is one-to-one. If none are matched then $AB$ is already interpolating by separation and (2). Otherwise write $AB=CD$ where $C$ is the subproduct of matched $A$-zeros and $D$ contains all the remaining zeros. Then $D$ is interpolating by (2) and separation at least $\gamma$.

Off the disks of radius $r$ about the zeros $a$ of $C$ we have
$$
 |C|\ge r\sigma/2=4t.
$$
Indeed for any finite subproduct and a zero $a$ of it, the product with that factor removed has modulus at least $\sigma$ at $a$ and hence at least $\sigma/2$ on the corresponding circle of radius $r$ by Schwarz–Pick. Apply the minimum principle off the disks for that finite product and then pass to the limit. The disks for $C$ are disjoint.

Consider the shift $S=(C-t)/(1-tC)=\Psi_C(-t)$. It has $\|S-C\|_\infty\le 2t/(1-t)<3t$. For **any** inner $Q$ with $\|Q-S\|_\infty<t/4$, Rouché on each disk gives one simple zero there; there are no other zeros and no singular factor by the lower bound outside. At such a zero $w$, we have
$$
 |C(w)|\ge t-(1+t)t/4>t/2,
$$
so $d(w,a)>t/2$ by Schwarz–Pick. The distance to the matched $B$-zero is therefore $>t/2-\gamma$, and to any other $D$-zero at least $\sigma-\gamma-r$. Distinct moved zeros are at distance at least $\sigma-2r$. Together with (2) this proves that $QD$ is a **single** interpolating Blaschke product throughout this neighborhood.

By norm continuity this applies to $Q=\Psi_C(h)$ for all $h$ in an open patch about $-t$. With $G$ the product of $D$ and the untouched $m-2$ factors, $G\Psi_C(h)$ is controlled there by the induction hypothesis. Apply §1 with $I_1=C$ and divisor $C$ to recover $GC$. This proves the claim with no assumption of separation between arbitrary factors.

## 4. Uniform control on all divisors of a fixed Blaschke product

Here is the precise auxiliary result we use from [Garnett–Nicolau, *Interpolating Blaschke products generate* $H^\infty$, Pacific J. Math. 173 (1996), 501–510](https://mat.uab.cat/~artur/data/interpoaltingblaschkeproductsgenerateH.pdf).

> Every Blaschke product $P$ can be written $P=P_1\cdots P_k$ with $P_i$ Blaschke products, so that for each $i$ there exist an inner $F_i$ and $a_i\in\mathbb D$ such that
> $$
>  \frac{P_i F_i-a_i}{1-\overline{a_i}P_iF_i}
> $$
> is CN.

This is an intermediate step of their proof, **not** an inference from its final density assertion. In their notation, the factorization $B=\prod_p B_p$ and auxiliary $B_p^*$ are on p. 506; the shift $C_p$ is displayed on p. 508 and proved a finite product of interpolating Blaschke products at the top of p. 509. Their assumption $|B(0)|>\beta$ on p. 503 is met by removing finitely many zeros first, which is possible by the Blaschke condition. Each removed factor can be adjoined separately with $F_i=1$ and $a_i=0$. No uniformity in the auxiliary parameters is needed.

Fix such a $P$ and put $I_i=P_iF_i$. At the parameter $h_i=-a_i$ the function $\Psi_{I_i}(h_i)$ is exactly the indicated shift. By relative openness in §2, it remains CN on an open parameter neighborhood. Their product is CN, hence controlled by §3 for every choice of parameters in this patch. The reconstruction lemma with $G=1$ now proves that the inner divisors of $P$ are **uniformly** controlled. In fact every inner divisor of $P$ is a Blaschke subproduct up to a constant, and its zeros with multiplicities can be allocated among the $P_i$ according to the factorization of $P$. This writes that divisor as a product of inner divisors $d_i$ of the $I_i$, as required in (1).

## 5. A common multiple giving a contradiction

If the conclusion of the theorem fails, choose $\Lambda_j\in\mathcal L$ with $M_j\ge\exp(j^2)$. By §3, $|\Lambda_j(1)|=o(M_j)$. Discard finitely many terms so it is at most $M_j/2$.

By [Marshall's theorem](https://home.uia.no/olavn/questmathpaper.pdf#page=12), the closed convex hull of Blaschke products is the closed unit ball of $H^\infty$. The functional $g\mapsto\Lambda_j(zg)$ has norm at least $(M_j-|\Lambda_j(1)|)/2$, since $\|(f-f(0))/z\|_\infty\le2$ for $f$ in the unit ball. Thus there is a Blaschke product $f_j$ vanishing at zero with $|\Lambda_j(f_j)|\ge M_j/8$.

Set $r_j=1-(j+1)^{-2}$. In the norm-continuous family of inner functions
$$
 b_{j,\theta}=\frac{r_j+e^{i\theta} f_j}{1+r_j e^{i\theta} f_j}
$$
the Fourier coefficient at frequency $+1$ is $(1-r_j^2)f_j$. Hence on a nonempty open set of angles
$$
 |\Lambda_j(b_{j,\theta})|\ge (1-r_j^2)M_j/16 .
$$
By [Frostman's theorem](https://mat.uab.cat/~artur/data/Frostmanshiftsofinnerfunctions2004.pdf#page=3), we can choose such an angle with $b_j=b_{j,\theta}$ a Blaschke product: the exceptional shift parameters have logarithmic capacity zero, and the parameters $-r_j e^{-i\theta}$ range over a nontrivial arc.

All $b_j$ divide one Blaschke product $P$. Indeed $b_j(0)=r_j$, so the sum of $-\log|a|$ over all zeros of all $b_j$, counting multiplicity, is $\sum_j-\log r_j<\infty$. Take the product over this combined zero multiset. Section 4 supplies $A<\infty$ and $\eta>0$ independent of $j$ such that
$$
 \frac{M_j}{16(j+1)^2}\le|\Lambda_j(b_j)|\le A M_j^{1-\eta}.
$$
This contradicts $M_j\ge\exp(j^2)$ and proves the theorem.
