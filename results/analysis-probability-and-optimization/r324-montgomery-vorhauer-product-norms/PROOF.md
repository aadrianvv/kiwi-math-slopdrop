# Coefficient norms of random polynomial products: averages and a Gaussian limit

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

*Proposed answer to Montgomery and Vorhauer, [Problem 21, p. 4](https://www.prometheus-us.com/asi/analysis2000/papers/montgomery_problems.pdf#page=4).*

The question asks how large the ratio $\|A\|_1\|B\|_1/\|AB\|_1$ usually is, or how large it is on average under a suitable model. Here $\|\cdot\|_1$ means the **sum of the absolute values of the coefficients**, not an integral over the unit circle. The model matters: for instance, nonnegative coefficients always give ratio one.

Take independent coefficients uniform in the same fixed nontrivial closed subgroup $H$ of the unit circle. Thus $H$ may be the signs, the $b$-th roots of unity for any $b\ge3$, or the entire circle. Write
$$
A(z)=\sum_{i=0}^{m-1} X_i z^i,\quad
B(z)=\sum_{j=0}^{n-1} Y_j z^j,\quad
AB(z)=\sum_{k=0}^{m+n-2}C_k z^k,\quad m\le n.
$$
Put $D=\sum_k|C_k|$, $R=mn/D$, and let $\ell_k$ be the number of terms in $C_k=\sum_{i+j=k}X_iY_j$. For $S_l$ the sum of $l$ independent uniform elements of $H$, define
$$
\mu=\sum_k\mathbb E|S_{\ell_k}|,\qquad
v=\sum_k\big(\ell_k-(\mathbb E|S_{\ell_k}|)^2\big).
$$
Let $G$ be a standard real normal if $H=\{\pm1\}$, and a circular complex normal with $\mathbb E|G|^2=1$ otherwise. Thus
$$
\kappa=\mathbb E|G|=
\begin{cases}
\sqrt{2/\pi}&\text{for signs},\\
\sqrt\pi/2&\text{otherwise}.
\end{cases}
$$

**Theorem 1.** As $m\to\infty$ with arbitrary $n\ge m$,
$$
R\ \sim\ \frac{\sqrt m}{\kappa(1+m/(3n))}
$$
in the sense that the quotient tends to one in probability and in every fixed finite $L^p$ ($p\ge1$). The arithmetic mean and limiting fluctuations are more precisely
$$
\mathbb E R=\frac{mn}{\mu}\left(1+\frac{v}{\mu^2}+o(n^{-1})\right),
\qquad
\frac{\mu}{\sqrt v}\left(\frac{R}{mn/\mu}-1\right)
\ \xrightarrow{\rm law}\ \mathcal N(0,1).
\tag{1}
$$
In particular this answers the average question for uniform counting on pairs of sign polynomials of prescribed degrees. If $m$ stays bounded as $n\to\infty$, the equivalent $mn/\mu$ still holds in every such $L^p$.

The limiting variance comes out as if distinct coefficients of the product were independent. In fact they are pairwise independent, but that alone would neither imply a Gaussian limit nor justify inversion under the expectation. We prove a general result for their empirical distributions.

**Theorem 2.** Suppose $m\to\infty$, $n\ge m$. For any real Borel $f$ of polynomial growth on $[0,\infty)$ whose discontinuity set is null for the law of $|G|$, set
$$
Z(f)=\sum_k w_k\left[
 f\left(\frac{|C_k|}{\sqrt{\ell_k}}\right)
 -\mathbb E f\left(\frac{|C_k|}{\sqrt{\ell_k}}\right)
 \right],
\quad \sum_k w_k^2=1,\quad \max_k|w_k|\le C/\sqrt n ,
$$
for deterministic real weights. Then $Z(f)$ converges in law to a centered Gaussian of variance $\operatorname{Var} f(|G|)$. For finitely many $f$ with the same weights the conclusion is joint, with covariance $\operatorname{Cov}(f(|G|),g(|G|))$.

For example this covers finite-dimensional fluctuations of the empirical distribution function of the normalized coefficient magnitudes, by using constant weights and indicators of intervals. For $f(u)=u$ and $w_k=\sqrt{\ell_k/(mn)}$ it gives $(D-\mu)/\sqrt{mn}$.

## 1. Independence of two diagonals

Regard the $X_i,Y_j$ as vertex variables of a bipartite graph. A coefficient corresponds to a matching of edges $i+j=k$. Any two distinct such matchings have acyclic union: two successive steps along an alternating path change the left index by the same nonzero increment, so the path cannot close. Products of independent Haar variables along the edges of a forest are independent Haar variables, by removing leaves successively. Hence $C_k$ has law $S_{\ell_k}$, and any two distinct $C_k$ are independent. In particular
$$
\mathbb E D=\mu,\qquad \operatorname{Var}D=v.
$$

By the ordinary real or planar central limit theorem $S_l/\sqrt l\Rightarrow G$. In the complex case uniformity under a rotation other than $\pm1$ gives isotropic covariance. All fixed absolute moments are uniformly bounded after normalization: in the expansion of a $2r$-th absolute moment a singleton index gives zero, so only $O_r(l^r)$ terms can survive. Hence moments also converge, and all test functions in Theorem 2 have converging means and variances under these laws. Now $\sum_k\ell_k=mn$, and the lengths are $1,\ldots,m-1$, followed by $n-m+1$ copies of $m$, followed by $m-1,\ldots,1$. Therefore as $m\to\infty$,
$$
\mu\sim\kappa n\sqrt m\left(1+\frac m{3n}\right),\qquad
v\sim(1-\kappa^2)mn. \tag{2}
$$
Uniformly for all $m\le n$, $\mu\asymp n\sqrt m$, since $\mathbb E|S_l|/\sqrt l$ is bounded above and bounded away from zero and $\ell_k\le m$.

## 2. A moment lemma

We give the short counting argument used to prove normality. Consider real random variables $Z$ expressed as a sum of a fixed finite number of forms
$$
\sum_{i_1,\ldots,i_s} K(i_1,\ldots,i_s)
   \prod_{a=1}^s\chi_a(U_{i_a}),
\tag{3}
$$
where $s\ge1$ is fixed, the $U_i$ are independent uniform elements of $H$, each $\chi_a$ is a nontrivial character, and the kernels vanish on repeated indices. The forms and kernels may be complex but their sum is real. Assume all Frobenius norms $\|K\|_2$ are bounded.

* All fixed moments of $Z$ are bounded.
* If $s\ge2$ in each form and, for every split of the slots into two nonempty parts, the matrix obtained by flattening the **entrywise absolute values** $|K|$ has operator norm $o(1)$, then
  $$
  \mathbb E Z^r =
  \begin{cases}
  (r-1)!!\,(\mathbb E Z^2)^{r/2}+o(1)& r\text{ even},\\
  o(1)& r\text{ odd}.
  \end{cases} \tag{4}
  $$

To see this, expand a fixed moment and group summands by the partition of slots into blocks of equal indices. Singleton blocks have zero expectation; no block can meet a form twice. For every other partition, the sum of the absolute products of kernels is at most the product of their Frobenius norms. Indeed drop distinctness between different blocks, take nonnegative absolute values and sum out one index at a time: an index occurs in at least two factors, so the sum of the product in that index is bounded by the product of the $\ell^2$ norms in that index, by Hölder and $\|\cdot\|_p\le\|\cdot\|_2$ for $p\ge2$ on counting measure. This proves boundedness.

Under the flattening hypothesis, any block meeting three or more forms contributes $o(1)$. Fix its label first and apply the preceding bound in the remaining labels. In the final sum over the fixed label bound one incident kernel's slice norm by its maximum, which is $o(1)$ by the one-slot flattening. At least two other incident kernels remain for the same $\ell^2$ estimate.

For partitions into blocks of size two, draw the graph on forms with an edge for each block. In a component of size at least three, choose two adjacent forms and contract their nonnegative kernels over all their shared labels, dropping distinctness for the upper bound. The resulting kernel has Frobenius norm $o(1)$ by the matrix inequality $\|AB\|_2\le\|A\|_{\rm op}\|B\|_2$ (here $\|\cdot\|_2$ is Frobenius): at least one of the forms is split nontrivially by the contraction. Summing out the other labels as before gives $o(1)$. Thus only pairings of entire forms remain. Summing separately in each pair gives a product of second moments after summing over the choices of forms. Any collision of labels between different pairs in this factorization is negligible by the bound for blocks of size at least three. This proves (4).

## 3. Flattening the matching coefficients

First take $f(u)=P(u^2)$ for a fixed real polynomial $P$. If $\ell_k=l$, expand
$$
P\left(\left|\frac{U_1+\cdots+U_l}{\sqrt l}\right|^2\right)
$$
in characters of the product group $H^l$, and omit the constant term to center it. Each character has support size $q\le 2\deg P$, and the nontrivial exponents come from a fixed finite list (taken modulo the group order if finite). Invariance under common rotation by $H$ rules out support size one. For each fixed pattern on $q$ coordinates the Fourier coefficient is $O_P(l^{-q/2})$: by permutation symmetry it occurs on at least $\binom lq$ supports and the total squared norm is bounded by the moment estimates in §1 and Parseval's identity.

Substituting the matching products $U_a=X_iY_{k-i}$ gives forms (3) on the disjoint sets of $X$ and $Y$ indices, with $2q$ slots. To specify a term order the selected left indices increasingly, put the matching right indices in the corresponding order, and record the $q$ nontrivial exponents. Each such exponent acts on both endpoints. There are finitely many types of forms, independent of $m,n$. The entries of the kernel for each type are supported on tuples
$$
(i_1,\ldots,i_q,j_1,\ldots,j_q),\quad
i_1<\cdots<i_q,\quad i_a+j_a=k\quad(1\le a\le q)
$$
for some $k$. The entry is bounded in absolute value by $C_P |w_k|\ell_k^{-q/2}$. Its Frobenius norm is bounded, since each $k$ has at most $\ell_k^q$ tuples and $k$ is determined by the tuple. In particular **all fixed moments are bounded without discarding any lengths**.

For the Gaussian limit, fix $0<\eta<1$ and retain first only diagonals with $\ell_k\ge\eta m$. All entries are now $O_{\eta,P,C}((nm^q)^{-1/2})$. In a flattening whose row fixes $u$ left and $v'$ right slots, the number of possible completions per row is at most
$$
F(u,v')=
\begin{cases}
n m^{q-u}&u>0,\ v'=0,\\
m^{q-v'+1}&u=0,\ v'>0,\\
m^{q-\max(u,v')}&u,v'>0 .
\end{cases}
$$
In the first two cases a fixed endpoint allows at most $n$ or $m$ choices for $k$, respectively; then each wholly unfixed pair has at most $m$ options. In the mixed case either a whole pair is fixed, determining $k$, or $u+v'$ different pairs are touched, giving at most $m^{1+q-u-v'}$ completions. The column bound is $F(q-u,q-v')$.

For every nontrivial split the product of these bounds is $O(nm^{q-1})$. Indeed, if both sides are mixed the product is at most $m^q$. If one side fixes only $u$ left slots, $1\le u<q$, the other bound is one and the first is at most $nm^{q-1}$; the analogous case of only right slots gives at most $m^q$. Splitting precisely into left and right gives $mn$, sufficient since $q\ge2$. The operator norm of the entrywise absolute flattening is thus $O_{\eta,P,C}(m^{-1/2})$ by the row and column sum bound.

By §2 the retained sum has Gaussian moments up to $o(1)$ with its own variance. The discarded part has second moment $O_{P,C}(\eta)$ by pairwise independence: there are at most $2\eta m$ discarded indices. The variance of the full sum tends to $\operatorname{Var}f(|G|)$ by §1, since bounded lengths carry vanishing squared weight. For clarity, for fixed $\eta$ the characteristic function of the retained sum differs by $o(1)$ at each fixed argument from that of the centered Gaussian with its own variance: pass in any subsequence to one where the variance converges and use (4) and moment determinacy of the normal law. Letting $\eta\downarrow0$ now proves the polynomial case.

Finally, polynomials in $u^2$ are dense in $L^2$ of the law of $|G|$. For instance if a square-integrable function is orthogonal to them, its signed measure in the variable $u^2$ has a Laplace transform analytic near zero, since $|G|^2$ has an exponential moment. All derivatives there vanish, so uniqueness gives zero. Approximate a general test $f$ in this $L^2$ norm. For each fixed approximant $P(u^2)$ the variance of the error sum tends to $\operatorname{Var}(f(|G|)-P(|G|^2))$ by pairwise independence, the continuity assumption and uniform moment bounds. This proves Theorem 2, including joint convergence by linear combinations.

## 4. Inverting the norm

We must control atypically small $D$, since a limit theorem for $D$ alone says little about $\mathbb E(1/D)$. For $u\ge0$ one has
$$
P_0(u^2)=u^2/2-u^4/32\le u,
$$
as is seen by maximizing $u/2-u^3/32$. Also $\mathbb E|S_l|^2=l$ and $\mathbb E|S_l|^4\le3l^2$ by counting the paired and all-equal labels. Hence
$$
D\ge D_0:=\sum_k\sqrt{\ell_k}\,P_0(|C_k|^2/\ell_k),\qquad
\mathbb E D_0\ge \frac{13}{32}\sum_k\sqrt{\ell_k}\ge\frac{13}{32}\mu.
$$
The polynomial moment bound of §3 with $w_k=\sqrt{\ell_k/(mn)}$ shows that $(D_0-\mathbb E D_0)/\sqrt{mn}$ has every fixed moment bounded uniformly over all $m\le n$. As $\mu\asymp n\sqrt m$, for each fixed $L$ this gives
$$
\mathbb P(D<\mu/5)\ll_L n^{-L}. \tag{5}
$$
Since $D\ge1$ deterministically by the constant coefficient, $\mu/D$ is at most $mn$. Outside the exceptional event (5) it is bounded by five, and tends to one in probability by $v/\mu^2\ll 1/n$. This proves convergence in every fixed finite $L^p$ even if $m$ stays bounded.

For $m\to\infty$, Theorem 2 and (2) give $Z=(D-\mu)/\sqrt v\Rightarrow\mathcal N(0,1)$, proving the second part of (1) by $\frac{\mu}{\sqrt v}(\mu/D-1)=-Z\,\mu/D$. Also $\mathbb E Z^2=1$, so $Z^2$ is uniformly integrable by convergence of the second moments to that of the limiting law. The exact expansion
$$
\frac{\mu}{D}=1-\frac{D-\mu}{\mu}
   +\frac{v}{\mu^2}Z^2\frac{\mu}{D}
$$
now gives the first part of (1): $\mathbb E[Z^2\mu/D]\to1$ by uniform integrability on $D\ge\mu/5$ and (5) on its complement, where $Z^2\le\mu^2/v=O(n)$. This proves Theorem 1. $\square$

## Context

* H. L. Montgomery and U. M. A. Vorhauer, [Some Unsolved Problems in Harmonic Analysis as found in Analytic Number Theory](https://www.prometheus-us.com/asi/analysis2000/papers/montgomery_problems.pdf#page=4), Problem 21. The question leaves the averaging model open; no model-independent value is asserted here.
* D. J. Katz and H. M. Vargas, [Moments of crosscorrelation demerit factors of binary sequences](https://arxiv.org/abs/2609.05771), study a related sum of **squares** for equal-length binary sequences. Reversing the second binary sequence turns convolution into aperiodic crosscorrelation. The test-function theorem above includes a Gaussian limit for that statistic as well; it does not give their exact finite moment formulas.
* B. Chen, X. Fang and Y. Zhang, [A Joint Functional Central Limit Theorem for the $L^p$-Norm Profile of Random Littlewood Polynomials](https://arxiv.org/abs/2611.34306), concern angular norms of a single polynomial, as opposed to coefficient norms of a product. Neither preprint is used in the proof.
