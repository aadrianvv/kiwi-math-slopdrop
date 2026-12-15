# Extensive root-majorization operators and their orbits

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r476.md). This is not peer review or formal verification.

**Research draft.** Proposed proof, pending independent specialist review.

## 1. Question and answer

Use \(D=d/dz\). Let \(\mathcal H_n\) be the monic real-rooted polynomials of degree \(n\). For \(p,q\in\mathcal H_n\), write \(p\preceq q\) if, counting multiplicities, each sum of the \(k\) largest roots of \(p\) is at most the corresponding sum for \(q\), with equality at \(k=n\). This is ordinary strong majorization. Let
\[
 \mathcal B_n=\{T:T\mathcal H_n\subseteq\mathcal H_n,\
                       p\preceq Tp\ \text{for all }p\in\mathcal H_n\},
\]
for complex-linear endomorphisms of the polynomial ring, and let \(\mathcal A'\) be the monoid preserving monicity, degree and hyperbolicity in every degree and preserving the mean of the roots. The latter is Borcea's global centered Laguerre–Pólya monoid.

[Borcea, *Convexity properties of twisted root maps*, Problem 2(i)–(ii), RMJM 38 (2008), p. 829](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-38/issue-3/Convexity-Properties-of-Twisted-Root-Maps/10.1216/RMJ-2008-38-3-809.pdf#page=21) ([preprint, first posted 2003, p. 12](https://arxiv.org/pdf/math/0312321#page=12)) asks for \(\mathcal B_n\), strictness relative to \(\mathcal A'\), and whether its orbit of every \(p\) is the entire majorization upper set. The orbit question is also posed at the end of [Borcea–Shapiro (2003), p. 698](https://www.numdam.org/item/10.1016/j.crma.2003.10.007.pdf#page=6).

**Theorem.** Fix \(n\ge2\). On degrees at most \(n\), the operators in \(\mathcal B_n\) are precisely the centered finite additive convolutions
\[
 T_q=\sum_{j=0}^n\frac{q_j}{(n)_j}D^j,\qquad
 q(z)=\sum_{j=0}^n q_j z^{n-j}\in\mathcal H_n,\quad q_1=0,\quad
 (n)_j=n!/(n-j)! .
 \tag{1}
\]
Here \(q_0=1\), and \(q=T_q z^n\).

* As endomorphisms of the whole ring, the inclusion \(\mathcal A'\subset\mathcal B_n\) is strict for every \(n\ge2\), simply because higher-degree inputs are unconstrained. After restricting both to degree at most \(n\), we have equality for \(n=2,3\), strict inclusion for \(n\ge4\).
* For \(p\in\mathcal H_n\),
\[
 \mathcal B_n p = \{r\in\mathcal H_n:p\preceq r\}
 \quad\Longleftrightarrow\quad n=2\ \text{or}\ p=(z-a)^n
 \ \text{for some real }a .
\]
In particular no semigroup of linear operators can realize all these upper sets in any fixed degree \(n\ge3\). Indeed every one of its members would belong to \(\mathcal B_n\).
* For fixed \(n\ge4\), the restrictions from \(\mathcal B_m\), \(m\ge n\), decrease strictly at each step to the restrictions from \(\mathcal A'\); in normalized coefficient coordinates their Hausdorff distance from this limit is \(\Theta_n(1/m)\) (§4).

**Scope and prior work.** A map is *extensive* if \(p\preceq Tp\); it is *isotone* if \(p\preceq r\) implies \(Tp\preceq Tr\). These are different conditions. Borcea's Theorems 6–7 and Corollary 4 in the cited paper give the global result, and he already explains the failure of the global orbit to cover the upper set for \(n\ge3\) and nonzero span. [Borcea–Brändén (2010), Theorem 1](https://arxiv.org/pdf/1005.5293#page=1) characterizes isotone maps, and is used below for sufficiency. We do not claim their classification or claim a solution here of the different hyperbolicity-preserver problem 2(iii). [Borcea–Shapiro (May 2026), Theorem 2.2, Proposition 4.1 and Corollary 5.1](https://staff.math.su.se/shapiro/Articles/Semigroups.pdf#page=4) also explicitly give the symbol classification inside the class of constant-coefficient operators, identify the resulting product with finite free additive convolution, and obtain its isotonicity. The point in (1) is the converse from **extensiveness in one degree**, which constrains the orbit even among operators that need not work in other degrees.

The polynomial extension sets in §4 are the hyperbolic-primitive sets studied by [Kostov (2004), Definition 1.3, Remark 3, Lemma 1.4 and Theorem 1.5](https://www.numdam.org/item/10.1016/j.crma.2004.05.010.pdf#page=3). The qualitative threshold at degree four and the normalized coefficient rescaling are already there. We give the operator interpretation, an explicit strictness test at every finite stage and a sharp order estimate; the upper estimate uses that same elementary rescaling.

## 2. Classification in one degree

Let \(T\in\mathcal B_n\). For real \(x_i\), set \(p(z)=\prod_{i=1}^n(z-x_i)\). The roots of \(Tp\) have the same sum and, by convexity of the square under majorization, at least the same sum of squares. Thus
\[
 [z^{n-2}] (Tp-p)\le0 .
\]
The expression on the left is multi-affine in \(x_1,\ldots,x_n\). A real affine function on the whole real line bounded above is constant; freezing all but one variable at a time gives
\[
 [z^{n-2}] (Tp-p)=-c\quad(c\ge0)
 \qquad\text{for every }p\in\mathcal H_n.
 \tag{2}
\]
In other words, the unnormalized variance increment is constant.

For \(p=(z-a)^n\), the monic polynomial
\[
 Q_a(z)=\big(T[(\,\cdot\,-a)^n]\big)(z+a)
\]
has real zeros summing to zero and with sum of squares \(2c\). Every coefficient of \(Q_a\) is therefore uniformly bounded in real \(a\); being polynomial in \(a\), it is constant. Hence \(T[(z-a)^n]=q(z-a)\) for the centered hyperbolic \(q=Tz^n\). This agrees with (1), since the right side of (1) commutes with translations and takes \(z^n\) to \(q\). Comparing coefficients of \(a\) gives equality on the entire space of degree at most \(n\).

Conversely for any \(q\in\mathcal H_n\), not necessarily centered, the map in (1) is invertible on degree at most \(n\), with unit diagonal and rank \(n+1\ge3\). Its algebraic symbol \(T_q[(z+w)^n]=q(z+w)\) is stable, i.e. nonvanishing when both variables have positive imaginary part. The degree of \(T_q z^n\) exceeds the degree of every \(T_q z^j\) for \(j<n\). Thus [Borcea–Brändén, Theorem 1](https://arxiv.org/pdf/1005.5293#page=1) gives hyperbolicity preservation in degree \(n\) and isotonicity. For \(p,q\in\mathcal H_n\) we have \(T_q p=T_p q\), since the coefficient of \(z^{n-\ell}\) is
\[
 \sum_{i+j=\ell} p_i q_j\,\frac{(n-i)!(n-j)!}{n!(n-\ell)!}.
\]
For centered \(q\), \(z^n\preceq q\). Therefore \(p=T_p z^n\preceq T_p q=T_q p\), proving sufficiency.

## 3. The exact orbit obstruction

Suppose \(q\) is centered but not \(z^n\). Every sum of its \(k\) largest zeros, \(1\le k<n\), is strictly positive. Consequently
\[
 q_\epsilon(z)=z^n-\epsilon z^{n-2}\preceq q
\]
for some sufficiently small \(\epsilon>0\). By §2,
\[
 p-\frac{\epsilon}{n(n-1)}p''=T_p q_\epsilon\preceq T_p q .
\]
The left side has a zero strictly above the largest root of \(p\) and one strictly below its smallest. Indeed outside either extreme,
\[
 \frac{p''(x)}{p(x)}=2\sum_{i<j}\frac1{(x-x_i)(x-x_j)}
\]
is positive, tends to zero at infinity and diverges at that extreme even if the root there is simple. Both extremes therefore move strictly outwards under every nonidentity action in (1).

If \(n\ge3\) and \(p\) has positive span, spread its two smallest roots apart by a sufficiently small equal and opposite increment while keeping the largest root fixed, provided the second smallest is below the largest. If not, spread the two largest apart while keeping the smallest fixed. The new list strictly majorizes the old one (the old pair is a convex combination of the new pair and its swap), but violates the strict motion of both extremes. This proves noncoverage.

If \(p=(z-a)^n\), translating arbitrary centered \(q\) by \(a\) produces all targets with the same mean. For \(n=2\), write \(p=(z-a)^2-b^2\) and \(q=z^2-d^2\): the output is \((z-a)^2-b^2-d^2\), giving exactly the upper set.

## 4. Restriction, strict nesting and sharp rate

Write \(E_{n,m}\) for the coefficient vectors \((c_0,\ldots,c_n)\) of \(\sum c_jD^j\) obtained by restricting \(\mathcal B_m\) to degree at most \(n\), \(m\ge n\). Thus \(c_0=1,\ c_1=0\), and these are the initial coefficients of a symbol for which
\[
 Q_m(z)=\sum_{j=0}^m(m)_j c_j z^{m-j}\in\mathcal H_m.
\]
Write \(E_{n,\infty}\) for the restrictions of \(\mathcal A'\). By [Borcea, Theorem 7 and Corollary 4](https://arxiv.org/pdf/math/0312321#page=10), these are exactly jets of real Laguerre–Pólya functions
\[
 \phi(t)=e^{-\gamma t^2}\prod_\nu (1-\alpha_\nu t)e^{\alpha_\nu t},
 \qquad \gamma\ge0,\quad \alpha_\nu\in\mathbb R,\quad
 \sum\alpha_\nu^2<\infty .
 \tag{3}
\]
The finite sets are nested since \(Q'_m/m=Q_{m-1}\) and Rolle's theorem applies. They contain \(E_{n,\infty}\) by Borcea's global theorem. Here and below “finite” refers to the degree of the extension, not the cardinality of a coefficient set.

For \(n=2,3\) all admissible jets extend. In degree two take the Gaussian factor in (3), since \(c_2\le0\). In degree three write \(Q_3=z^3-3a z-2b\), where \(a\ge0\) and \(b^2\le a^3\) by real-rootedness. Put \(\lambda=\sqrt[3]b\). The function
\[
 (1-\lambda t)e^{\lambda t}\exp(-(a-\lambda^2)t^2/2)
\]
has coefficients \(c_2=-a/2,\ c_3=-b/3\), precisely the required ones.

For any \(m\ge n\ge4\) let \(Q_m=(z-a)^2(z-b)^{m-2}\) with \(a<b,\ 2a+(m-2)b=0\). Its first \(n\) symbol coefficients cannot extend to \(m+1\). Otherwise the normalized derivative of that extension would be hyperbolic of degree \(m\) with the same first four coefficients below the leading one as \(Q_m\), hence the same first four root power sums. The sum of \((x-a)^2(x-b)^2\) over its roots would be zero, forcing each root to be \(a\) or \(b\); their sum fixes the multiplicities. But \(Q_m\) cannot be the normalized derivative of a real-rooted polynomial. Multiple derivative zeros must be zeros of the original polynomial, since away from those roots the logarithmic derivative is strictly decreasing on the real axis. The primitive would therefore vanish at both \(a,b\), contradicting the fixed strict sign of \(Q_m\) in between. This proves strict nesting at every stage.

For the quantitative assertion impose \(c_2=-1/2\) and use the maximum norm on the remaining coordinates, denoting the resulting slices by \(E^*_{n,m}\). They are compact for finite \(m\), since the roots \(r_i\) of \(Q_m\) satisfy
\[
 \sum r_i=0,\qquad\sum r_i^2=m(m-1).
\]
Put \(\rho_i=r_i/\sqrt{m(m-1)}\) and take
\(\phi_m(t)=\prod_i(1-\rho_i t)\), a symbol in (3) since \(\sum\rho_i=0\). Its coefficients satisfy
\[
 [t^j]\phi_m=\frac{(m)_j}{(m(m-1))^{j/2}}c_j
             =(1+O_n(m^{-1}))c_j,\qquad j\le n ,
\]
with exact agreement through \(j=2\). They are uniformly bounded by Cauchy's estimate, since \(|1-w|\le\exp(-\operatorname{Re}w+|w|^2/2)\) and hence \(|\phi_m(t)|\le e^{|t|^2/2}\). This is the coefficient rescaling in Kostov's argument, in our normalization. It gives distance \(O_n(1/m)\) to \(E^*_{n,\infty}\).

For clarity, \(E^*_{n,\infty}\) is closed. Each symbol (3) on this slice has \(2\gamma+\sum\alpha_\nu^2=1\), hence the same growth bound \(e^{|t|^2/2}\). A locally uniformly convergent subsequence exists from any sequence of such symbols, and the limit is Laguerre–Pólya by the defining closure under locally uniform approximation by real-rooted polynomials. Its constant and linear terms are \(1,0\), so it again has form (3). Thus the finite slices intersect in exactly the global slice. Dilating the symbol variable proves the analogous equality of the unnormalized intersection; \(c_2=0\) gives only the identity by zero variance.

Finally every symbol (3) with \(c_2=-1/2\) satisfies
\[
 c_4-\tfrac18=[t^4]\log\phi=-\tfrac14\sum\alpha_\nu^4\le0.
\]
For even \(m\), take the roots of \(Q_m\) equally split between \(\pm\sqrt{m-1}\); for odd \(m\), use a single zero and split the rest equally between \(\pm\sqrt m\). Both belong to the normalized slice. Binomial expansion gives respectively
\[
 c_4=\frac{m-1}{8(m-3)},\qquad c_4=\frac m{8(m-2)}.
\]
Both exceed \(1/8\) by \(\gg1/m\). This proves the matching lower bound for the Hausdorff distance for every fixed \(n\ge4\).
