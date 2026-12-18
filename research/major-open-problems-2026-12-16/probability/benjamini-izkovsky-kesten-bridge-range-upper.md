# Spectral-edge upper bounds for the range of Markov bridges

**Research manuscript; independently checked within the project.** Benjamini–Izkovsky–Kesten's [Open Problem 3 (2007, arXiv proof version p. 8)](https://arxiv.org/pdf/math/0605050#page=8) asks whether, whenever the normalized range of a bridge has a limit in probability, it is at most the unconditioned escape probability, without the subexponential return hypothesis (1.9). We prove this, with an exponential upper tail around the smaller spectral-edge escape bound, without assuming a limit exists. Both of their settings, simple random walks on vertex-transitive graphs and symmetric generating walks on Cayley graphs [(1.3)–(1.8)](https://arxiv.org/pdf/math/0605050#page=3), are included. The proof in fact needs no symmetry or graph regularity, only a suitable uniform lower bound on short first returns for the sharp homogeneous conclusion.

BIK's Theorem 1 already gives the exponential upper tail under (1.9); [Okamura (2014), Corollary 2.4](https://alea.impa.br/articles/v11/11-15.pdf#page=7) extends this subexponential-return case to certain inhomogeneous graphs. BIK's Theorem 3 gives the stronger *two-sided* law at the spectral-edge value subject to (1.22)–(1.23). [Tang, first preprint (2021), Remark 5.9](https://arxiv.org/pdf/2106.03174v1#page=18) explains how a middle-return estimate (5.2) would yield that two-sided law, and the revised [Tang (2022), §6](https://arxiv.org/pdf/2106.03174v2#page=20) treats related first-return problems. Our use of BIK's short last-exit window and its residue-class Chernoff bound is classical. The new step is applying this argument at the critical convergence parameter, after an exactly bridge-preserving, possibly killed Doob transform. Targeted searches did not locate a prior treatment giving this conclusion at arbitrary return rates. No general two-sided limit or answer to BIK Open Problem 2 is claimed.

## 1. Statement

Let \(P\) be an irreducible Markov kernel on a nonempty finite or countably infinite set \(V\), with root \(o\). Put \(E_n=\{X_n=o\}\), \(u_n=P^n(o,o)\), and \(R_n=|\{X_0,\ldots,X_{n-1}\}|\), under initial state \(X_0=o\). Write
\[
 f_r(x)=\Pr_x(X_r=x,\ X_j\ne x\ \text{for }1\le j<r),
 \qquad \rho=\text{radius of convergence of }\sum_{n\ge0}u_n z^n .
\]
In the notation of BIK, \(\rho\) is the **inverse** of the usual spectral radius for a symmetric walk. Define
\[
 F_*=\lim_{M\to\infty}\inf_{x\in V}\sum_{r=1}^M \rho^r f_r(x).
\]
Then \(F_*\in[0,1]\). For every \(\varepsilon>0\), there are \(c>0,n_0<\infty\) such that for every \(n\ge n_0\) with \(u_n>0\),
\[
 \Pr_o\!\left(\frac{R_n}{n}>1-F_*+\varepsilon\ \middle|\ E_n\right)\le e^{-cn}.
 \tag{1}
\]
If the first-return law \(f_r(x)=f_r\) does not depend on \(x\), for example if \(P\) admits a transitive symmetry group, then \(F_*=F(\rho)=\sum_{r\ge1}\rho^r f_r\). Since \(\rho\ge1\), this gives \(1-F(\rho)\le1-F(1)\), the latter exactly the escape probability in Open Problem 3. If \(\rho>1\), the inequality is strict, since some \(f_r>0\). In particular on a Cayley graph with the original BIK symmetric positive generating weights, amenability is necessary for (1.12) in their Open Problem 1, by their equivalence of amenability and (1.9). This does not prove its sufficiency. Including time \(n\) in the range makes no difference on \(E_n\).

## 2. The countable-state critical transform

Irreducibility provides a positive-probability return, and \(u_{n+m}\ge u_nu_m\), by allowing a visit at time \(n\). Thus \(1\le\rho<\infty\) and \(u_n^{1/n}\to\rho^{-1}\) along \(n\) with \(u_n>0\). To see the latter including every possible period, fix \(\ell\ge1\) with \(u_\ell>0\), and choose one \(b_j\ge0\) with \(u_{b_j}>0\) in each residue class \(j\) modulo \(\ell\) admitting such a time. For all sufficiently large admissible \(n\) in that class, write \(n=b_j+k\ell\), giving \(u_n\ge u_{b_j}u_\ell^k\). The resulting lower limit is at least \(u_\ell^{1/\ell}\). The supremum over \(\ell\) of these roots agrees with their limsup, since multiples of each \(\ell\) have at least the same root. This proves the limit and
\[
 \rho^n u_n=\exp(o(n))\quad\text{along admissible }n.
 \tag{2}
\]

For \(0<t<\rho\) put \(G_t(x,o)=\sum_{n\ge0}t^n P^n(x,o)\) and \(h_t(x)=G_t(x,o)/G_t(o,o)\). Fix paths \(x\to o\) and \(o\to x\) of lengths \(a,b\ge0\), each having positive probability (allow length zero at the root). Then
\[
 t^aP^a(x,o)\le h_t(x)\le\big(t^bP^b(o,x)\big)^{-1}.
\]
The first bound follows by appending an arbitrary \(o\)-loop to an \(x\to o\) path, and the second by prefixing an \(o\to x\) path to a path counted by \(G_t(x,o)\). In particular all these Green values are finite for \(t<\rho\), and \(h_t(x)\) is bounded and bounded away from zero for each fixed \(x\) as \(t\uparrow\rho\). A diagonal subsequence yields \(h(x)>0\) for every \(x\), with \(h(o)=1\). The identity
\[
  t P h_t(x) = h_t(x)-\mathbf 1_{\{x=o\}}/G_t(o,o)
\]
and Fatou's lemma show \(\rho P h(x)\le h(x)\), whether or not the Green function diverges at \(\rho\).

Set \(\widehat P(x,y)=\rho P(x,y)h(y)/h(x)\) for \(x,y\in V\), and put the missing row mass into a new absorbing state \(\partial\). We use \(\widehat{\Pr}_o\) for the resulting Markov law. A live path \((x_0,\ldots,x_n)\) has its old probability multiplied by \(\rho^n h(x_n)/h(x_0)\). Hence each closed path of length \(n\) has exactly the same multiplier \(\rho^n\), the conditional law given \(E_n\) is unchanged, and \(\widehat{\Pr}_o(E_n)=\rho^n u_n\). The same identity for first-return paths rooted at each \(x\) proves \(\widehat{\Pr}_x(T_x^+=r)=\rho^r f_r(x)\). Thus every partial sum defining \(F_*\) lies in \([0,1]\), and the monotone limit is well defined. No transitivity of the transformed kernel is used.

## 3. Short last-exit windows survive the transform

Let \(M\ge1\), \(a_M=1-\inf_x\sum_{r=1}^M \rho^r f_r(x)\), and for \(i+M<n\) define
\[
 Y_i=\mathbf 1\{X_i\in V,\ X_{i+r}\ne X_i\text{ for }1\le r\le M\}.
\]
On \(E_n\) all states are live. The last index in \(\{0,\ldots,n-1\}\) visiting each vertex is counted by \(Y_i\) if \(i+M<n\), so
\[
 R_n\le M+\sum_{i=0}^{n-M-1}Y_i\quad\text{on }E_n .
\]
Under the transformed law, conditional on the history through \(i\), the expectation of \(Y_i\) is at most \(a_M\): at a live state use the transformed first-return law, and at \(\partial\) the indicator is zero. Thus for \(s>0\)
\[
  \widehat{\mathbb E}_o(e^{sY_i}\mid\mathcal F_i)
  \le 1+(e^s-1)a_M.
\]
For each residue class \(j\) modulo \(M\), the previous \(Y_i\) in that class is measurable by the start of the next window. If the class has \(k_j\) windows, iteration of the last inequality gives \(\widehat{\mathbb E}_o\exp(s\sum_{i\equiv j}Y_i)\le (1+(e^s-1)a_M)^{k_j}\). No independence under the bridge is asserted. The same estimate works when a window hits \(\partial\): it uses the transformed first-return law before possible absorption.

Choose \(M\) so \(a_M\le 1-F_*+\varepsilon/4\). For large \(n\), \(M\le \varepsilon n/4\); on \(E_n\) the event in (1) forces \(\sum_iY_i>n(a_M+\varepsilon/2)\). Some residue class therefore has \(\sum_{i\equiv j}Y_i> k_j(a_M+\varepsilon/2)\), since \(\sum_j k_j=n-M\le n\). Choose \(s>0\) small enough that \(\log(1+(e^s-1)a_M)<s(a_M+\varepsilon/4)\). Each \(k_j=n/M+O(1)\), so the exponential Markov inequality and the finite union over \(j\) bound the transformed probability of the event intersected with \(E_n\) by \(M\exp(-s\varepsilon\,\min_j k_j/4)\). Dividing by \(\widehat{\Pr}_o(E_n)\), which is subexponential by (2), proves (1).
