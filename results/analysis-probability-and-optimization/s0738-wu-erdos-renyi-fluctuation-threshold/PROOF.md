# The sharp square-root degree threshold in Wu’s Erdős–Rényi fluctuation question

Research draft, 18 December 2026; independently checked within the project, not externally refereed. [Wu (2019), Problem 1, printed p. 316](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0049#page=2) asks whether his centered complete-graph fluctuation theorem (3) remains valid for the degree-normalized Erdős–Rényi system (4) whenever \(np_n\to\infty\). [Shkolnikov–Yeung (July 2026), Theorem 2.4 and Example 2.6(b)](https://arxiv.org/pdf/2607.07598#page=9) already prove a quenched degree-normalized ER fluctuation theorem above \(np_n\gg\sqrt n\) in their smooth global-field setup, and [explicitly predict sharpness for ER](https://arxiv.org/pdf/2607.07598#page=5); their sharpness example concerns a different spatial-kernel model. We give actual sharpness in Wu’s ER model with a bounded smooth drift, including a nonzero critical Gaussian shift for a specific test, and a stronger **annealed full-path** upper bound above that threshold with bounded Lipschitz drift. No claim about Wu’s Problem 2.

## 1. Statement

Use the model of the companion [hidden-density paper](../s0434-wu-hidden-graph-observation/wu-hidden-dense-graph-density-not-estimable.md), including undirected independent off-diagonal edges, diagonal entries 1, actual degree \(D_i=\sum_j A_{ij}\), and fixed finite \(T\). Let \(d_n=np_n\) be the prospective mean degree, and let \(P_{p_n}\) and \(Q\) be the annealed labeled path law and the complete-graph labeled path law. For \(d_n\ge1\) and every bounded Lipschitz interaction,
\[
 D_{\rm KL}(P_{p_n}\|Q)\le C_{b,T,d}\frac{n}{d_n^2}.
 \tag{1}
\]
The bound is uniform in \(n,p_n\) and the common graph-independent initial state as in the companion. Thus when \(d_n/\sqrt n\to\infty\) all complete-graph path-test limits transfer in the annealed law, in particular Wu's finite-dimensional empirical-path CLT (3). The estimate does not assert quenched equivalence of full path experiments.

For the lower statement fix dimension two and initial state zero, set \(b((u,v),(u',v'))=(0,\sin u')\), and take a fixed time \(t\in(0,\min(T,1)]\) and the bounded continuous empirical-path test \(\varphi(x)=\cos(x_2(t))\). Write
\[
 a=e^{-t/2},\qquad s^2=\operatorname{Var}\!\left(\int_0^t\sin W(u)\,du\right)>0,\qquad
 \tau^2=\operatorname{Var}(\cos W(t))>0
\]
for scalar standard Brownian \(W\). The mean-field value of \(\varphi\) is \(a\). If \(d_n\to\infty\) but \(d_n/\sqrt n\to0\), then
\[
 d_n\bigl(\langle\varphi,\mu_n\rangle-a\bigr)\longrightarrow -a s^2/2
 \quad\text{in probability},
 \tag{2}
\]
so the centered \(\sqrt n\) statistic tends to \(-\infty\) in probability. If \(d_n/\sqrt n\to\gamma\in(0,\infty)\), then
\[
 \sqrt n\bigl(\langle\varphi,\mu_n\rangle-a\bigr)
     \ \Longrightarrow\ N\!\left(-a s^2/(2\gamma),\,\tau^2\right).
 \tag{3}
\]
For this test above the threshold the limit is centered of variance \(\tau^2\). Thus \(d_n\gg\sqrt n\) is necessary and sufficient for the unchanged centered CLT *universally over the model*, among sequences with \(d_n\to\infty\): a failing sequence has a subsequence with bounded \(d_n/\sqrt n\) and hence a further subcritical or critical subsequence captured by (2)–(3). This is not a claim that all interactions have the same critical correction.

## 2. The KL estimate: sparse posterior row bounds

Retain \(B^G,B^*,\delta_G\) from the companion and write \(d_n=d_*\) in this proof to distinguish it from the state dimension. At deterministic \(x\), the prior mean of row \(B_i^G(x)\) differs from \(B_i^*(x)\) by \(O(1/d_*)\): the self weight satisfies \(\mathbb E D_i^{-1}=[1-(1-p_n)^n]/d_*\), and conditional on the degree the other neighbors are a uniform subset.

The prior centered row, in every unit projection, has subgaussian scale \(C/\sqrt{d_*}\). To see this, subtract the projected complete mean from each entry, take the sum over selected neighbors, and trim the denominator below \(d_*/2\) as in the companion. A one-edge bounded difference is then \(C/d_*\). In the Doob martingale revealing the \(n-1\) Bernoulli edges, each increment is \(a_j(A_{ij}-p_n)\) with predictable \(|a_j|\le C/d_*\), so the sum of conditional variance bounds is at most \(C n p_n/d_*^2=C/d_*\). For \(|\theta|\le c d_*\), the conditional estimate \(e^x\le1+x+C'x^2\) for bounded \(x\), iterated over the increments, gives log-mgf at most \(C\theta^2/d_*\). For \(|\theta|>c d_*\) this also follows from boundedness of the centered row itself. The trimmed and real ratios differ only when \(D_i<d_*/2\), with probability \(O(e^{-c d_*})\) by the binomial lower-tail bound. Their discrepancy is bounded, so its centered subgaussian scale is \(C/\sqrt{d_*}\) by the same symmetrization argument as in the companion. This bound has used the independent prior, not a degree-conditioned graph law. Entropy duality for each incident star gives, at any deterministic \(x\) and any star-law posterior \(\pi_i\),
\[
 \|\mathbb E_{\pi_i}B_i^G(x)-\mathbb E_{\mu_{p_n,i}}B_i^G(x)\|^2
 \le (C/d_*)\,D_{\rm KL}(\pi_i\|\mu_{p_n,i}).
 \tag{4}
\]

Next bound the total graph information without requiring the simultaneous concentration of all degrees. Couple the graph process \(X^G\) and the complete process \(Z\) with the same noises and initial state. Use the graph-dependent norm \(\|x\|_D^2=\sum_i D_i\|x_i\|^2\). The averaging matrix \(P=D^{-1}A\) is a contraction for this norm by Jensen and \(\sum_i D_iP_{ij}=D_j\). Thus \(B^G\) is uniformly Lipschitz in this norm for every graph. The common-noise difference has drift
\[
 B^G(X^G)-B^G(Z)+\delta_G(Z).
\]
The complete process \(Z\) is independent of the graph. At fixed \(z\), conditional on the off-diagonal degree \(K=D_i-1\), the variance of a sum of \(K\) values sampled uniformly without replacement from the bounded off-diagonal row is at most \(CK\) (e.g. expand the covariances of the sample indicators after subtracting the population mean). The squared conditional mean discrepancy of the normalized row from the complete drift is \(O(D_i^{-2})\). Hence
\(\mathbb E[D_i\|\delta_{G,i}(Z)\|^2\mid Z]\le C\).
Gronwall in the weighted norm gives
\[
 \mathbb E\sup_{s\le T}\|X^G(s)-Z(s)\|_D^2\le C_T n,
 \qquad
 \mathbb E\int_0^T\|B^G(X^G)-B^G(Z)\|_D^2\,ds\le C_T n .
\]
For \(D_i\ge d_*/2\) these inequalities control unweighted squares upon dividing by \(d_*/2\). At the other rows use the deterministic bounds \(\|X_i^G-Z_i\|\le2T\|b\|_\infty\) and \(\|B_i^G(X^G)-B_i^G(Z)\|\le2\|b\|_\infty\), and expected number \(O(n e^{-c d_*})\) of such rows. Therefore both corresponding unweighted integrated squares are \(O_T(n/d_*)\). In particular \(B^*(X^G)-B^*(Z)\) is controlled in the **unweighted** norm by the uniform complete-graph Lipschitz constant. Combining with the prior row-square estimate for \(\delta_G(Z)\) gives
\[
 \mathbb E\int_0^T\|\delta_G(X^G)\|^2\,ds\le C_T n/d_*.
\]
Girsanov and the joint entropy chain rule now give \(I(G;X_{[0,T]})\le C_T n/d_*\).

Finally take the posterior incident-star laws given the observed past, and sum (4) over \(i\). By the independent-prior star chain-rule inequality in the companion, this sum of relative entropies is at most twice the whole-graph posterior relative entropy. The predictable projected discrepancy \(\widehat\delta\) in the observation filtration consequently satisfies
\[
 \mathbb E\|\widehat\delta(t)\|^2
 \le C\left(n/d_*^2+I(G;X_{[0,T]})/d_*\right)
 \le C_T n/d_*^2 .
\]
The innovation Brownian motion and reverse Girsanov identity from the companion yield (1). This weighted-norm proof allows \(d_*\to\infty\) arbitrarily slowly; only the upper conclusion of vanishing KL requires \(d_*\gg\sqrt n\).

## 3. A direct ER counterexample and the critical shift

In the displayed triangular model the first coordinates are iid Brownian \(U_i\). At time \(t\), the second coordinates are \(V_i+M_i\), where \(V_i\) are iid \(N(0,t)\), independent of all \(U\)'s and \(G\), and
\[
 M_i=(P Z)_i,\qquad Z_j=\int_0^t\sin U_j(s)\,ds .
\]
The \(Z_j\)'s are iid centered, bounded, of variance \(s^2>0\). For example the covariance of the two sine evaluations at positive times \(u,v\) is \(\tfrac12 e^{-|u-v|/2}(1-e^{-2\min(u,v)})>0\). The mean-field drift of the second coordinate is zero. Conditional on \(G\), \(\mathbb E M_i^2=s^2/D_i\) and \(\mathbb E M_i^4\le C/D_i^2\). The binomial lower tail gives \(\mathbb E D_i^{-2}\le C/d_*^2\) and \(d_*D_i^{-1}\to1\) in \(L^2\) for \(d_*\to\infty\) (on \(|D_i-d_*|\le d_*/2\) use \(|d_*D_i^{-1}-1|\le 2|D_i-d_*|/d_*\), and bound the complement by the exponential tail). Hence \(n^{-1}\sum_i d_*/D_i\to1\) in \(L^2\), without independence of the degrees.

For conditional quadratic-form variance, independence and bounded fourth moments of \(Z_j\) give
\[
 \operatorname{Var}(\|P Z\|^2\mid G)\le C\,\operatorname{tr}((PP^{\mathsf T})^2).
\]
For \(i\ne j\), the numerator \(C_{ij}=\sum_\ell A_{i\ell}A_{j\ell}\) of the graph row overlap consists of \(2A_{ij}\) plus an independent \(\mathrm{Bin}(n-2,p_n^2)\). Thus \(\mathbb E C_{ij}^2\le C[(np_n^2)^2+np_n^2+p_n]\). On \(D_i,D_j\ge d_*/2\) the square of their row overlap is at most \(16 C_{ij}^2/d_*^4\). On the complement use that row overlap is at most 1 and its failure probability at most \(C e^{-c d_*}\). Diagonal squares are \(D_i^{-2}\). Summation yields
\[
 \frac{d_*^2}{n^2}\mathbb E\operatorname{tr}((PP^{\mathsf T})^2)
  \le C\bigl[p_n^2+1/n+d_*^2e^{-c d_*}\bigr].
\]
For \(p_n\to0\) and \(d_*\to\infty\) this tends to zero; combined with the conditional mean \(s^2\sum D_i^{-1}\), it proves
\[
 \frac{d_*}{n}\sum_i M_i^2\longrightarrow s^2\quad\text{in }L^2 .
 \tag{5}
\]

Now condition on the graph **and all first-coordinate noises**. The independent \(V_i\) give
\[
 \langle\varphi,\mu_n\rangle-a
  =\frac1n\sum_i(\cos V_i-a)
    +\frac a n\sum_i(\cos M_i-1)+R_n ,
\]
where \(R_n\) is conditionally centered and \(\mathbb E[nR_n^2]\le C/d_*\): use independence and \(|\cos(V_i+M_i)-\cos V_i|\le|M_i|\). Taylor's formula bounds the difference between the middle term and \(-a\sum_i M_i^2/(2n)\) in \(L^1\) by \(C/d_*^2\). If \(d_*/\sqrt n\) is bounded, then \(p_n\to0\), so (5) applies. In the subcritical regime the first term vanishes after multiplication by \(d_*\), and altogether we obtain (2). At the critical scale the first term is the ordinary iid CLT, the remainder is negligible on the \(\sqrt n\) scale, and (5) gives the deterministic shift (3). If \(d_*/\sqrt n\to\infty\), the middle term itself is bounded in \(L^1\) by \(C/d_*=o(n^{-1/2})\) as required, even when \(p_n\) does not tend to zero.

For this same test under the complete graph at every \(n\) the \(\sqrt n\) statistic has centered limit \(N(0,\tau^2)\) by the last argument. Thus (2) also implies full labeled-path TV distance tends to one below the threshold for this example, by comparing the statistic on the \(d_n\) scale to its complete-graph limit zero. At criticality (3) yields a strictly positive limiting lower bound on TV by a separating half-line test. We do not identify critical TV exactly.

## 4. Prior and scope

[Shkolnikov–Yeung, arXiv:2607.07598, §1.5.2, Assumption 2.1, Theorem 2.4, Examples 2.6(b)–2.7](https://arxiv.org/pdf/2607.07598) explicitly distinguish their quenched, degree-normalized ER positive theorem at \(np_n\gg\sqrt n\) and their demonstrated sharpness in a different, deterministic spatial model. Their global fluctuation field is on time marginals in a negative Sobolev space with smooth interaction and transport/moment assumptions, and their ER example has zero diagonal. We credit their sufficient exponent and sharpness prediction; (1) concerns the whole annealed labeled path experiment for Wu’s original bounded Lipschitz equation, and §§1,3 supply actual ER sharpness and the explicit critical bias. [Coppini–Luçon–Poquet (2023)](https://arxiv.org/abs/2206.06655) analyze global and local fluctuations with expected-degree normalization and a different sufficient density condition. Neither the original \(np_n\to\infty\) LLN nor a possibly valid fluctuation theorem with a finite-\(n\) or bias-corrected centering is contradicted.
