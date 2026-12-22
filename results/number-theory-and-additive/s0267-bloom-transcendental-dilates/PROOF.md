# Bloom’s transcendental-dilate conjecture and the sharp joint growth profile

[Thomas F. Bloom, *A polynomial Freiman–Ruzsa inverse theorem for function fields*, Discrete Analysis 2025:24](https://doi.org/10.19086/da.145176), [Conjecture 1 in the published arXiv version](https://arxiv.org/html/2501.11580v2#S2), asks whether, for every real transcendental \(\xi\) and finite nonempty \(A\subset\mathbb R\), the bounds \(|A+A|\le K_1|A|\), \(|A+\xi A|\le K_2|A|\), \(K_1,K_2\ge2\), imply \((\log K_1)(\log K_2)\gg\log |A|\) with an absolute constant. We prove this, with one argument that also determines the sharp anisotropic joint growth for any number of algebraically independent scalars.

**Theorem.** Let \(F\) be a characteristic-zero field, let \(\lambda_1,\ldots,\lambda_d\in F\) be algebraically independent over \(\mathbb Q\), and put \(\lambda_0=1\). For finite \(A\subset F\) with \(n=|A|\ge2\), put \(L=\log n\), \(q_i=\log(|A+\lambda_i A|/n)\), and \(Q=\min_{0\le i\le d}q_i\). Then
\[
 Q\prod_{i=1}^d q_i\ \ge\ c_d L^d. \tag{1}
\]
Conversely, for every \(n\ge2\) and \(0<u_i\le L\) satisfying \((\min_{0\le i\le d}u_i)\prod_{i=1}^d u_i\ge L^d\), there is an \(n\)-point set with \(q_i\le C_d u_i\) for every \(0\le i\le d\). This is a statement about simultaneous upper allowances up to dimension-dependent factors, not an exact leading constant. At \(d=1\), (1) gives \(q_0q_1\ge c_1\log n\), resolving the stated real conjecture. At any \(d\), it gives \(\max_{1\le i\le d}q_i\gg_d(\log n)^{d/(d+1)}\), even before forming the mixed sum.

## 1. A uniformly quantitative entropy increment

All entropies use natural logarithms. For independent finitely supported random variables \(U,V\) in a totally ordered abelian group, write \(a=H(U), b=H(V), s=a+b\), \(W=U+V\). There is an absolute \(c>0\) such that
\[
 H(W)-s/2\ \ge\ c\min(s,1). \tag{2}
\]
Also \(H(W)\ge\max(a,b)\), by conditioning on either summand. We give the near-zero part explicitly because a qualitative positive entropy increment for each \(s>0\) does not suffice.

**Small \(s\).** Take \(0<s\le\epsilon=e^{-8}\). Translate one most likely atom of each variable to zero, and let \(I=1_{\{U\ne0\}}, J=1_{\{V\ne0\}}\) with means \(p,q\). Since \(a\ge-\log(1-p)\ge p\) and \(a\ge h_2(p)\ge p\log(1/p)\), with analogous inequalities for \(b,q\), we have \(p+q\le s/\log(1/s)\). Here \(h_2\) denotes the binary entropy. Write \(a_1=H(U\mid I=1)\), \(b_1=H(V\mid J=1)\), setting these to zero for null events. Given the two flags, the inputs are independent; on the \(11\) branch the sum entropy is at least \(\max(a_1,b_1)\), and on single-active branches it is exactly the corresponding one-variable entropy. Thus
\[
 H(W)\ \ge\ s-pq\min(a_1,b_1)-H(I,J\mid W).
\]
Indeed, insert \(H(I,J)=h_2(p)+h_2(q)\) into the chain rule. The OR of the flags is recoverable from \(1_{\{W\ne0\}}\) except possibly on the \(11\) branch when the nonzero values cancel. Thus its conditional entropy given \(W\) is at most \(h_2(pq)\): the error indicator reconstructs the OR and its probability is at most \(pq\le1/2\). Conditional on OR \(=1\) there are at most three flag pairs. Therefore
\[
 pq\min(a_1,b_1)+H(I,J\mid W)
 \le (p+q)(s+\log 3)+h_2(pq)\le s/4.
\]
For the last bound use \(pq\le s^2\), \(h_2(s^2)\le s^2(1+2\log(1/s))\), and \(0<s\le e^{-8}\). The case \(s=0\) is trivial.

**\(s\ge\epsilon\).** Fix \(0<\delta\le1/4\) with \(h_2(\delta)\le\epsilon/8\). If, say, \(V\) has an atom of mass \(1-r\), \(r\le\delta\), condition on whether it takes that value. This gives \(H(W)\ge(1-r)a+r H(V\mid V\text{ off the atom})=s-h_2(r)-ra\), at least \(s/2+\epsilon/8\). Otherwise both laws have largest atom at most \(1-\delta\). Choose a threshold for each law so that the upper and lower classes both have probability in \([\alpha,1-\alpha]\), \(\alpha=\delta/2\). This is possible by stopping the cumulative mass at its first value at least \(\alpha\); the overshoot is at most \(1-\delta\). Denote the upper-class probabilities by \(p,q\), the thresholds by \(u_0,v_0\), and let \(D=1_{\{W>u_0+v_0\}}\). Given the two input classes, \(D\) is 0 on lower/lower and 1 on upper/upper. If its means on upper/lower and lower/upper are \(x,y\), the differences in its means conditional on the upper versus lower class of \(U\), respectively \(V\), are
\[
 (1-q)x+q(1-y),\qquad (1-p)y+p(1-x).
\]
Their sum is at least \(2\alpha\), so one is at least \(\alpha\). The mutual information between that input-class flag and \(D\) is at least \(2\alpha^3(1-\alpha)\), by the Bernoulli relative entropy inequality \(D_{\rm KL}(\mathrm{Bern}(z)\Vert\mathrm{Bern}(z'))\ge2(z-z')^2\) (the second derivative in the first variable is at least 4). It is bounded above by \(I(U;W)=H(W)-b\) or \(I(V;W)=H(W)-a\), respectively, by data processing. The other difference is nonnegative. This proves (2) uniformly.

For an immediate conditional version, suppose that two independent pairs \((U,P),(V,P')\) give independent random conditional entropy values \(a_P,b_{P'}\). Set \(h=\mathbb E a_P\), \(h'=\mathbb E b_{P'}\). Conditional inequality (2) and the individual-entropy bound yield
\[
 G:= H(U+V\mid P,P')-(h+h')/2
 \ \ge\ c\mathbb E\min(a_P+b_{P'},1),\qquad
 G\ \ge\ \tfrac12\mathbb E|a_P-b_{P'}|.
\]
By independence and Jensen, \(\mathbb E|a_P-h|\le2\mathbb E|a_P-b_{P'}|\). The 1-Lipschitz property of \(t\mapsto\min(t,1)\) then gives
\[
 G\ \ge\ c_*\min(h,1),\qquad c_*=(c^{-1}+4)^{-1}. \tag{3}
\]
In particular, random laws which have very large entropy on rare conditioning events do not evade the increment.

## 2. Entropy along the monomial lattice

Put \(K=\mathbb Q(\lambda_1,\ldots,\lambda_d)\). Express the \(K\)-linear span of \(A\) in a finite basis, and clear the same nonzero polynomial denominator in all coordinates of every element of \(A\). Algebraic independence identifies \(K\) with \(\mathbb Q(t_1,\ldots,t_d)\), so this is an injective \(K\)-linear coordinate mapping of the span sending \(A\) into a finite tuple of polynomial rings. It preserves all the sumset sizes in the theorem and changes multiplication by \(\lambda_i\) to multiplication by \(t_i\). Equivalently, each point is a finitely supported monomial array indexed by \(\mathbb Z^d\), whose coefficients belong to \(\mathbb Q^m\) with a translation-invariant lexicographic order. No coordinate compression is needed.

Let \(X,X'\) be independent uniform points of the image of \(A\). Order monomial indices lexicographically, which is invariant under translation, and put \(h_z=H(X_z\mid X_{<z})\), inserting zero coordinates outside the finite support. Then \(\sum_z h_z=L\). For \(e_i\) the \(i\)-th unit vector and \(e_0=0\), the output at \(z\) of the \(i\)-th pair sum is \(X_z+X'_{z-e_i}\). Condition on the two prefixes \(X_{<z},X'_{<z-e_i}\). They determine the entire output prefix \(<z\), and the two conditional input laws are independent. Both the maximum bound and (3) apply. The chain rule, summing over the finite output support, and \(H(X+t_iX')\le\log|A+\lambda_i A|\) therefore give
\[
 q_i\ge c_*\sum_z\min(h_z,1)\quad(0\le i\le d),\qquad
 q_i\ge\sum_z (h_{z-e_i}-h_z)_+\quad(1\le i\le d). \tag{4}
\]
In the first estimate the averaged input entropy \((h_z+h_{z-e_i})/2\) sums to \(L\). In the second estimate use conditional entropy at least \(\max(h_z,h_{z-e_i})\). The finite-prefix argument does not depend on the order of the infinite zero coordinates.

For \(t>0\) let \(E_t=\{z:h_z>t\}\), and let \(\pi_i\) omit coordinate \(i\). By layer cake, the second bound in (4) is at least \(\int|\pi_i E_t|\,dt\): in each nonempty \(i\)-fiber the point beyond its largest coordinate belongs to \((E_t+e_i)\setminus E_t\). By Hölder followed by discrete Loomis–Whitney,
\[
 \left(\prod_{i=1}^d q_i\right)^{1/d}
 \ \ge\ \int \left(\prod_{i=1}^d|\pi_i E_t|\right)^{1/d}dt
 \ \ge\ \int_{\{E_t\ne\varnothing\}} |E_t|^{(d-1)/d}\,dt. \tag{5}
\]
Loomis–Whitney follows, for example, by summing the entropy chain rule for the coordinate deletions of a uniform point of \(E_t\): each retained coordinate has at least its full-prefix conditional entropy and is retained \(d-1\) times. At \(d=1\) the projection of a nonempty set is a singleton. Let \(M=\sum_z\min(h_z,1)\le Q/c_*\). For \(t\ge1\), \(|E_t|\le M\). Hence (5) gives \(\sum_z(h_z-1)_+\le (M\prod_{i=1}^d q_i)^{1/d}\), with the zero contribution understood if \(M=0\). Adding the truncated part yields
\[
 L\ \le\ Q/c_*+\left((Q/c_*)\prod_{i=1}^d q_i\right)^{1/d}.
\]
Finally \(q_i\ge\log(3/2)\): two sets of size \(n\ge2\) in a totally ordered additive group have sum size at least \(2n-1\) by the increasing staircase, and the preceding polynomial model is ordered additively. Since also \(q_i\ge Q\), the first term is absorbed by a dimension-dependent multiple of the second. This proves (1). For Bloom's original \(K_1,K_2\), replace the actual factors by the stated upper bounds; no restriction that the actual factors be at least two is used.

## 3. Sharpness and arbitrary finite scalar families

Given the \(u_i\) in the theorem, set \(h_i=\lceil L/u_i\rceil\) for \(1\le i\le d\); use this integer length only in this paragraph, distinct from the preceding entropy profile. Let \(m=\prod_i h_i\), \(B=\prod_{i=1}^d\{0,\ldots,h_i-1\}\), and choose \(R=\lceil n^{1/m}\rceil\). The set
\[
 A_*=\left\{\sum_{z\in B}a_z\lambda_1^{z_1}\cdots\lambda_d^{z_d}:\quad 0\le a_z<R,\ a_z\in\mathbb Z\right\}
\]
has size \(R^m\ge n\). Moreover \(m\le2^d L^d/\prod_i u_i\le 2^d\min_{0\le i\le d}u_i\), and \(m\log R\le L+m\log2\). The ordinary sum has at most \((2R)^m\) possibilities. The \(i\)-th dilated sum has at most \((2R)^{m(1+1/h_i)}\), since the monomials now occupy \(B\cup(B+e_i)\). Any \(n\)-point subset of \(A_*\) therefore has \(q_0=O(m)\) and \(q_i=O(m+L/h_i)=O_d(u_i)\). In particular the product exponents, including the one-dilate balance, cannot be improved up to constants.

More generally, for any fixed finite tuple \(\boldsymbol\mu=(\mu_1,\ldots,\mu_k)\) in a characteristic-zero field, let \(d=\operatorname{trdeg}_{\mathbb Q}\mathbb Q(\boldsymbol\mu)\ge1\). Then
\[
 \inf_{|A|=n}\log\frac{|A+\mu_1 A+\cdots+\mu_k A|}{n}
 \ =\ \Theta_{\boldsymbol\mu}((\log n)^{d/(d+1)}). \tag{6}
\]
Indeed a maximal algebraically independent subtuple \(\lambda_1,\ldots,\lambda_d\) gives the lower bound by (1), since each pair sum translates into the full sum by fixing the other input points. For the upper bound, \(\mathbb Q(\boldsymbol\mu)\) is finite-dimensional, say of dimension \(b\), over \(\mathbb Q(\lambda_1,\ldots,\lambda_d)\). Fix a basis. Multiplication by each \(\mu_j\), and by 1, is a \(b\times b\) rational-function matrix. Clear their common denominators by one nonzero polynomial so that all resulting matrix entries have integral coefficients and coordinate degrees bounded by a fixed \(D\). Take polynomial coefficient boxes in all \(b\) basis directions, supported on \([0,h-1]^d\), with digits in \(\{0,\ldots,R-1\}\), \(R=\lceil n^{1/(b h^d)}\rceil\). The box cardinal is \(R^{b h^d}\). After multiplication of the entire mixed sum by the chosen denominator, its coefficient arrays have \(b(h+D)^d\) coordinates and each coefficient has absolute value at most \(C R\) with \(C\) fixed (sum the absolute coefficients of all the matrix entries). Thus even after choosing an arbitrary \(n\)-point subset of the box, the log-growth is \(O_{\boldsymbol\mu}(h^d+(\log n)/h)\). Take \(h\) comparable to \((\log n)^{1/(d+1)}\). The entirely algebraic case \(d=0\) has bounded log-growth by the same coefficient-box argument and is classical.

## Priority and limits

- Bloom's exact target is [Conjecture 1, lines 313–323 of v2](https://arxiv.org/html/2501.11580v2), also stated there in v1 with \(K_i>2\). His Theorem 4 proves a function-field analogue in positive characteristic; the present proof is not a claim of a new positive-characteristic theorem or inverse Freiman theorem.
- [Conlon–Lim, *Sums of transcendental dilates*, Theorem 1.1 and Lemma 2.1](https://arxiv.org/html/2212.10128v2) already prove the sharp one-dilate \(\sqrt{\log n}\) bound without recording the actual ordinary doubling. They cite the single-dilate digit box in [Konyagin–Łaba, Remark 2](https://www.math.ubc.ca/~ilaba/preprints/polyg_distances.pdf#page=14), whose footnote credits Ben Green, and credit the single-dilate reduction to Krachun–Petrov. Here the new information is the product with ordinary doubling, the full anisotropic joint profile, and its transcendence-degree consequence. [Conlon–Lim, *Sums of algebraic dilates*, Introduction](https://arxiv.org/html/2508.18586v1) records the earlier qualitative superlinearity for a tuple with one transcendental and studies the all-algebraic case at its finer linear-growth scale.
- [Haghighatshoar–Abbe–Telatar, *A new entropy power inequality for integer-valued random variables*, Theorems 2–3 and Lemmas 6–8](https://arxiv.org/pdf/1301.4185#page=2) already develop positive one-coordinate entropy increments with spiky/balanced branches, including conditional independent copies. Their ideas are antecedents for §1; we supply the linear small-entropy estimate and uniform conditional use needed here, rather than treating qualitative positivity as sufficient. The novel combination is entropy along translation-invariant polynomial prefixes and anisotropic lattice boundary.
- A targeted search of the final journal version, author bibliographies, later dilates work, Bloom's arXiv identifier, and the campaign/comparison repositories did not yield an exact earlier proof. This is a provisional priority check, not a claim of exhaustive literature coverage.
