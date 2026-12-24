# Uniform first differences of Gaussian binomials and the Stanley–Zanello conjecture

**Priority correction (17 December 2026).** [Jaime Nistal’s public proof](https://github.com/n1stal/conjecture-lab/blob/fd342d82b13372a41d92fd246e77983bcb55b44f/PalomarPackages/StanleyZanello/PROOF.md), listed 2 December 2026, already proves the exact named Conjecture 1.1(iv). This manuscript is an independent proof of that scope, not a first solution. Any novelty for the broader comparison with arbitrary smaller heights or for the uniform first-difference estimate is still under review.

Proof draft, 17 December 2026. Main result proves the entire eventual statement of [Stanley–Zanello, Conjecture 1.1(iv)](https://arxiv.org/pdf/1711.10033#page=2). This is not a claim about all smaller widths or a uniform bound independent of the fixed height.

Write \(G_{h,w}(q)={w+h\brack h}_q\) for nonnegative integers \(h,w\), and \(G_{0,w}=1\). Its degree is \(hw\). For each fixed \(k\ge5\) there is \(N_0(k)\) such that the following holds for every integer \(n\ge N_0(k)\), every \(r\in\{0,\ldots,k-1\}\), and every integer \(l\ge0\) with \(rl\le kn\) and \(rl\equiv kn\pmod2\). Set \(s=(kn-rl)/2\). Then
\[
G_{k,n}(q)-q^sG_{r,l}(q)
\]
has nonnegative unimodal coefficients if and only if \(s\ne1\). It is symmetric about \(kn/2\). In the range \(n/2\le j\le\lfloor kn/2\rfloor\) its first differences are in fact strictly positive for every allowed \(s\), including \(s=1\).

**Exact named scope.** Stanley–Zanello use \(m=n+k\), \(r=k-2\), \(b=l+k-2\), and \(k(m-b)/2+b-2k+2=s\). Their admissibility conditions are \(m\ge k\), \(k-2\le b\le(km-4k+4)/(k-2)\), \(k(m-b)\) even. Our \(s=1\) is precisely \(b=(km-4k+2)/(k-2)\), when an integer. Thus for each fixed \(k\ge5\), the single threshold works for **all** admissible \(b\). Part (iv) is an eventual-in-\(m\) statement; the original Reiner–Stanton Conjecture 9 and its small parameter cases are not asserted separately here.

## 1. A uniform, centered estimate

Put \(D_{h,w}(j)=[q^j] (1-q)G_{h,w}(q)\), taking negative-index coefficients to be zero. For \(h\ge2\) put \(P_h(u)=[q^u]\prod_{i=2}^h(1-q^i)^{-1}\); also \(P_1(u)=[q^u]1\). Let \(x_+=\max(x,0)\), and let \(\rho_h\) be the density of the sum of \(h\) independent uniform variables on \([0,1]\). For \(h\ge4\), define
\[
W=w+\frac{h+1}{2},\qquad \beta_h=\frac{(h-1)(h+2)}4,\qquad
e_h=\max(h-4,\lfloor h/2\rfloor-1).
\]
We prove, uniformly for every \(w\ge0\) and \(0\le j\le hw\), that
\[
D_{h,w}(j)=\frac{W^{h-2}}{h!}\rho_h'\!\left(\frac{j+\beta_h}{W}\right)+O_h(W^{e_h}). \tag{1}
\]
In particular \(e_h=h-4\) for \(h\ge5\). The identity
\[
\frac{hW}{2}-(j+\beta_h)=\frac{hw}{2}-j+\frac12\tag{2}
\]
is important: the limiting derivative does not vanish at the last integer on the left half.

In the denominator series defining \(P_h\), put \(t=1-q\) and expand its pole at \(q=1\):
\[
\prod_{i=2}^h(1-q^i)^{-1}=\frac{t^{-(h-1)}}{h!}
 \left(1+\frac{h(h-1)}4t+O_h(t^2)\right).
\]
Indeed \(1-q^i=it[1-(i-1)t/2+O_i(t^2)]\). Every other pole is at a root of unity and has order at most \(\lfloor h/2\rfloor\). Partial fractions, including \([q^u] (1-q/\zeta)^{-a}=\zeta^{-u}\binom{u+a-1}{a-1}\), give for integers \(u\ge0\)
\[
P_h(u)=\frac1{h!}\left[\binom{u+h-2}{h-2}+
 \frac{h(h-1)}4\binom{u+h-3}{h-3}\right]
 +O_h((u+1)^{e_h})
 =\frac{(u+\beta_h)^{h-2}}{h!(h-2)!}+O_h((u+1)^{e_h}).
\]
The quadratic-order truncation of the pole at 1 leaves degree at most \(h-4\). The coefficient of \(u^{h-3}\) in the sum in brackets is \((h-2)\beta_h/(h-2)!\). For \(u<0\), \(P_h(u)=0\), and \((u+\beta_h)_+^{h-2}\) is nonzero at only finitely many such integers, with size bounded in terms of \(h\).

The numerator of \((1-q)G_{h,w}\) is \(\prod_{i=1}^h(1-q^{w+i})\) over that same denominator. For \(S\subseteq[h]\) of size \(v\), its contribution is \((-1)^v P_h(j-vW-\delta_S)\), with \(\delta_S=\sum_{i\in S}(i-(h+1)/2)\). Within each cardinality \(v\) one has \(\sum_{|S|=v}\delta_S=0\) by equal incidence of each index. All \(\delta_S=O_h(1)\), and all arguments are \(O_h(W)\) in absolute value. On that whole interval the derivative of \(F(x)=x_+^{h-2}\) is Lipschitz with constant \(O_h(W^{h-4})\), including at \(x=0\). Taylor's formula with Lipschitz derivative therefore gives
\[
\sum_{|S|=v}F(j+\beta_h-vW-\delta_S)=\binom hv F(j+\beta_h-vW)+O_h(W^{h-4}),
\]
uniformly even when \(j\) is within bounded distance of a numerator knot. Substitution into the coefficient expansion proves (1), since the simplex inclusion–exclusion volume for the uniform sum gives
\[
\rho_h(x)=\frac1{(h-1)!}\sum_{v=0}^h(-1)^v\binom hv(x-v)_+^{h-1}.
\]
Identity (2) follows from the definitions.

## 2. An estimate taking the center into account

The density \(\rho_2\) is triangular and symmetric about 1. Inductively,
\(\rho_h'(x)=\rho_{h-1}(x)-\rho_{h-1}(x-1)\) for \(h\ge3\). For \(0<x<h/2\), \(x\) lies in the interior of the support of \(\rho_{h-1}\); it is strictly closer than \(x-1\) to its center \((h-1)/2\). Since the previous density strictly decreases with distance from its center within its support and is zero outside, \(\rho_h'(x)>0\); symmetry finishes the induction. At the center of every \(h\ge4\),
\[
\rho_h''(h/2)=\rho_{h-1}'(h/2)-\rho_{h-1}'((h-2)/2)
 =-2\rho_{h-1}'((h-2)/2)<0 .
\]
Consequently for \(x\in[1/3,h/2]\), \(\rho_h'(x)\ge c_h(h/2-x)\) for some \(c_h>0\): use the derivative at the center and compactness on the remaining interval. Also \(|\rho_h'(x)|\le C_h|h/2-x|\) on \([0,h]\), by boundedness of its second derivative there. These statements require \(h\ge4\) and apply to \(k\) in particular.

For \(n/2\le j\le kn/2\), the scaled argument in (1) is in \([1/3,k/2]\) for all large \(n\). Put \(\Delta=kn/2-j\). Equations (1)–(2) give the lower bound
\[
D_{k,n}(j)\ge c'_k(n+1)^{k-3}(\Delta+1)\tag{3}
\]
uniformly in this range once \(n\) is large enough: the main term is at least a constant times \((n+1)^{k-3}(\Delta+1/2)\), whereas the error is \(O_k((n+1)^{k-4})\).

For the lower Gaussian binomial, set \(u=j-s\); if \(u<0\) its first difference is zero. Otherwise \(u\le rl/2\) and \(rl/2-u=\Delta\), the **same** central displacement. For \(r\ge4\), apply (1)–(2) and the Lipschitz upper bound:
\[
|D_{r,l}(u)|\le C_r(l+1)^{r-3}(\Delta+1)
  \le C'_k(n+1)^{k-4}(\Delta+1),\tag{4}
\]
using \(e_r\le r-3\), \(r\le k-1\), \(l\le kn/r\). The scaled argument is in \([0,r/2]\) even when \(l=0\). For \(r=1,2,3\), each denominator coefficient \(P_r(u)\) for \(u\ge0\) is at most \(u+1\) (at most one solution per choice of the number of 2's for \(r=3\)); the at most \(2^r\) inclusion–exclusion terms with nonnegative arguments thus give \(O_k(n+1)\), which also suffices in (4). For \(r=0\) first differences have absolute value at most 1. Hence (3) dominates (4) by an entire factor of order \(n\), simultaneously for all possible \(r,l,j\) in the specified central range.

## 3. The edge and the exception

For \(0\le j\le n/2\) the upper first difference is \(P_k(j)\), since the numerator shifts are all at least \(n+1\). If \(s>j\), there is no subtraction. Otherwise, for \(r\ge1\) one has \(l=(kn-2s)/r\ge(k-1)n/r\ge n\); thus the lower first difference is exactly \(P_r(j-s)\). When \(s\ne1\), fix once and for all an expression \(s=2a+3b\) with nonnegative integers \(a,b\) (empty for \(s=0\)). Add these parts to each partition of \(j-s\) into parts from \(\{2,\ldots,r\}\). This is an injection to the partitions counted by \(P_k(j)\), proving the edge inequality. For \(r=0\), the centered constant term does not enter this range for \(n>0\). This proves nonnegative first differences from the coefficient of \(q^0\) up to \(\lfloor kn/2\rfloor\); symmetry about \(kn/2\) gives nonnegative unimodality, even when the first and last coefficients cancel.

If \(s=1\), the coefficients in degrees \(0,1,2\) are \(1,0,2-\mathbf 1_{\{rl>0\}}\) when \(n\ge2\), since the upper rectangle has dimensions at least 2. They have a strict valley, independent of the higher coefficients. This is the sole unimodality exception and is the one recorded in [Stanley–Zanello, p. 2](https://arxiv.org/pdf/1711.10033#page=2).

## 4. Prior and exact boundary

- Stanley–Zanello, *A generalization of a 1998 unimodality conjecture of Reiner and Stanton*, [J. Combin. 11 (2020), 111–126](https://doi.org/10.4310/JOC.2020.v11.n1.a5), arXiv:1711.10033v2 (2017), Conjecture **1.1(iv)**; Theorems 2.2 and 2.3 prove \(k\le4\) and \(k=5\), respectively. Their reduction to finitely many top \(b\)'s is not needed here.
- Koutschan–Uncu–Wong, *A Unified Approach to Unimodality of Gaussian Polynomials*, [arXiv:2302.04067v2](https://arxiv.org/abs/2302.04067), ISSAC 2023, §4, Theorems 12–13, proves the cases \(k=6,7\) by exact computer algebra. Our proof adds \(k\ge8\) relative to these partials and compares arbitrary smaller fixed heights as well.
- The asymptotic method has exact precedent. Stanley–Zanello, [*Some asymptotic results on \(q\)-binomial coefficients*](https://math.mit.edu/~rstan/papers/qbc.pdf), Ann. Comb. 20 (2016), §2, use the pole at 1, root-of-unity control, and the volume distribution for fixed scaled positions, and Theorem 2.6 gives the even-height fixed-offset central first difference with a factor \(2c+1\). The point of (1) here is the **single uniform estimate with a centered half-step and a remainder smaller by a full power at the center**, proved by averaging each numerator cardinality class, without requiring odd/even separate formulas. The familiar unimodality/strict unimodality of an individual Gaussian binomial does not compare two aligned first differences.
- [Chen–Jia, *Semi-invariants of Binary Forms Pertaining to a Conjecture of Reiner and Stanton*](https://cam.tju.edu.cn/research/downAchiev.php?id=524) prove a same-width comparison for height difference and widths at least 8; their theorem does not compare the arbitrary lower widths quantified here.
- Phan's Oct. 2026 [*Analytic q-inequalities and a proof of Bergeron’s conjecture*](https://hexagonmath.org/pdf/2610.00579v1), Lemmas 5.4–5.5, uses Irwin–Hall smoothing to bound individual coefficients; §8.6 explicitly separates Zanello's stronger unimodality conjecture. Its Bergeron/Troyka claims concern coefficientwise positivity in an unshifted setting, not the first-difference comparison here. Targeted checks for later exact Stanley–Zanello results (title, citation, exact conjecture and Gaussian binomial difference searches, including AI repositories) found the \(k=6,7\) proof above but no general exact overlap. This is a priority screen, not an exhaustive priority claim.
