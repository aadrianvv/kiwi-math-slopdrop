# Sharp logarithmic lookahead for uniform sampling on a Galton–Watson level

The target is a precise information-limited version of [Lyons–Pemantle–Peres, *Unsolved Problems Concerning Random Walks on Trees*, Question 3.6, p. 10 of the authors’ PDF](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=10), [published 1997](https://link.springer.com/chapter/10.1007/978-1-4612-1862-3_18). They ask how efficiently one can approximately uniformly sample a leaf of a finite nonregular tree. Here the tree is a Galton–Watson tree truncated at depth \(n\), and a sampler commits to one root-to-leaf path without backtracking and with a fixed depth of advance information, allowed to grow with \(n\). This gives an exact threshold in the advance-information model, not a claim about unrestricted query complexity or about Question 3.2 for arbitrary consistent flows. [Sinclair–Jerrum (1989)](https://people.eecs.berkeley.edu/~sinclair/approx.pdf#page=1), cited in the problem, establish the connection between approximate subtree counts and near-uniform sampling; their algorithms have access to estimates for the complete descendant counts. The upper rule below instead uses only actual *short-frontier* counts with a calibration against the random full tree. Targeted searches did not locate this sharp lookahead threshold.

**Model and theorem.** Let \(T\) have a nonconstant offspring law \(Z\ge1\) with \(1<m=\mathbb E Z<\infty\) and \(0<\sigma^2=\operatorname{Var}Z<\infty\). Write \(Z_n=|T_n|\), \(U_{T,n}\) for the uniform law on the \(n\)th generation, and \(\mathbb P_{\rm GW}\) for the tree law. Before choosing the next edge from depth \(j\), a sampler with parameter \(r\in\{0,\ldots,n-1\}\) may see the entire tree truncated at global depth \(\min(n,j+r+1)\), together with all previous choices and independent internal randomness. No deeper information and no backtracking are allowed. Let \(P_{T,n}\) be its conditional output law. With \(r=r_n\), we have:
* If \(n/m^r\to0\), an explicit policy has \(\mathbb E_{\rm GW}\|P_{T,n}-U_{T,n}\|_{\rm TV}\to0\). It chooses a child in proportion to its number of descendants at the furthest visible level.
* If \(n/m^r\to\infty\), then \(\mathbb E_{\rm GW}\|P_{T,n}-U_{T,n}\|_{\rm TV}\to1\), uniformly over all policies in this model. This applies to nonstationary, history-dependent policies and in particular to ones seeing only the corresponding local descendant tree.

Thus the sharp window center is \(r=\log_m n\), with the two opposite signs of a diverging additive offset giving the two extremes. These are convergence statements in mean and hence in probability over the tree for the conditional errors. This note does not assert an all-policy profile in a bounded window about \(\log_m n\).

## 1. The reference observation law

Put \(W_j=Z_j/m^j\). The branching variance computation gives
\[
 \sup_j\mathbb E W_j^2\le 1+\frac{\sigma^2}{m(m-1)}=:C_0.
\]
Indeed the martingale increments have variances \(\sigma^2m^{-j-2}\) for the increment from generation \(j\) to \(j+1\). In particular \(W_j\) converges a.s. and in \(L^2\) to \(W\) of mean one. The branching decomposition \(W=m^{-1}\sum_{i=1}^{Z}W^{(i)}\) yields \(q=\mathbb P(W=0)=\mathbb E q^Z\). Since \(Z\ge1\) and \(\mathbb P(Z>1)>0\), \(q\) is 0 or 1; the mean rules out 1.

On complete pairs of tree and end vertex \(v\in T_n\), use the reference law
\[
 Q(dT,v)=m^{-n}\mathbb P_{\rm GW}(dT)\,1_{\{v\in T_n\}}.
\]
Its tree marginal is \(W_n\mathbb P_{\rm GW}\), and conditional on the tree its vertex is uniform. The actual sampler defines \(P(dT,v)=\mathbb P_{\rm GW}(dT)P_{T,n}(v)\). Let \(k=n-r\); for \(0\le j\le k\) let \(\mathcal F_j\) record the tree up through depth \(j+r\) and the selected prefix \(v_j\) of length \(j\). At stage \(j<k\), reveal the next layer and then select the next child. An allowed randomized sampler can be represented by conditional child probabilities \(p_i\) after this reveal, since its independent seeds give no information about later layers when conditioned on the observed tree and path.

Before the reveal, let \(N_j\) be the number of vertices of depth \(r\) below \(v_j\). It is \(\mathcal F_j\)-measurable and positive. The new layer below these vertices has total \(S_j=\sum_{\ell=1}^{N_j}Z_\ell\). For each child \(i\) of \(v_j\), let \(N_i'\) count its depth-\(r\) descendants after the reveal, so \(\sum_iN_i'=S_j\) and \(N_{j+1}\) is the chosen child's \(N_i'\).
* Under \(P\), the newly exposed offspring variables have their ordinary independent laws, since the previous choices and independent randomness only used the exposed tree.
* Under \(Q\), the reveal law relative to the ordinary one has density \(u_j=S_j/(mN_j)\); the prefix then chooses child \(i\) with \(q_i=N_i'/S_j\). Indeed, for a partially exposed tree with given prefix, the conditional total weight in \(Q\) is proportional to expected number of level-\(n\) extensions of that prefix. It is \(m^{n-j-r}N_j\) before the reveal and \(m^{n-j-r-1}S_j\) after, and the corresponding child contribution is \(m^{n-j-r-1}N_i'\). Offspring newly exposed outside the selected subtree are not tilted.

For all \(j\le k\), \(N_j\) under \(Q\) has the size-biased generation-\(r\) law:
\[
 \mathbb E_Q F(N_j)=m^{-r}\mathbb E_{\rm GW}[Z_r F(Z_r)].
 \tag{1}
\]
To see this, sum over the possible \(j\)th ancestor of \(v\), then its descendants at depth \(n-j\). Conditional on its visible \(r\) levels the expected number of these descendants is \(m^{n-j-r}Z_r\); the expected number of \(j\)th ancestors is \(m^j\), and the prefactor \(m^{-n}\) gives (1). In particular \(\mathbb E_Q N_j\le C_0m^r\) and \(\mathbb E_Q(1/N_j)=m^{-r}\).

## 2. Lower side: all policies

For \(N\ge1\), write \(U_N=(Z_1+\cdots+Z_N)/(mN)\), for independent copies of \(Z\). There is a fixed \(\gamma>0\) such that
\[
 \mathbb E\sqrt{U_N}\le 1-\gamma/N \qquad\text{for every }N\ge1.
 \tag{2}
\]
In fact \(1-\mathbb E\sqrt{U_N}=\frac12\mathbb E(\sqrt{U_N}-1)^2\). The finite-variance nondegenerate CLT gives \(a,b,p>0\) such that \(a/\sqrt N\le |U_N-1|\le b/\sqrt N\) has probability at least \(p\) for all large \(N\), which yields the claimed lower bound on this difference using \((\sqrt{U_N}-1)^2=(U_N-1)^2/(1+\sqrt{U_N})^2\). The finitely many other \(N\) have a strict Jensen gap because their sums are nonconstant.

At each observation step, the conditional Hellinger affinity of the two transition laws is
\[
 \mathbb E_{\rm ordinary}\!\left[\sqrt{u_j}\sum_i\sqrt{p_iq_i}\right]
 \le \mathbb E_{\rm ordinary}\sqrt{u_j}\le e^{-\gamma/N_j}.
\]
The first inequality is Cauchy–Schwarz for the two child distributions. If \(D_j=dP|_{\mathcal F_j}/dQ|_{\mathcal F_j}\), the conditional affinity identity implies
\[
 Y_j=\sqrt{D_j}\exp\!\left(\gamma\sum_{i<j}1/N_i\right)
 \quad\text{is a nonnegative \(Q\)-supermartingale},\qquad
 \mathbb E_Q Y_0\le1 .
\]
This also holds on zero-density histories by assigning both sides zero there. The likelihoods exist since \(Q\) is positive on every available child and its reveal law is equivalent to the ordinary one; the initial \(Q\) law has density \(W_r>0\) relative to the ordinary initial truncation.

Set \(a=k/m^r\) and \(S=\sum_{j<k}1/N_j\). By Cauchy–Schwarz \(S\sum_{j<k}N_j\ge k^2\). Equation (1) and Markov show \(Q(S<\sqrt a)\le C_0/\sqrt a\). On the other event use \(Y_k\), and on this exceptional event use Cauchy–Schwarz and \(\mathbb E_Q D_k=1\), to obtain
\[
 \mathbb E_Q\sqrt{D_k}
 \le e^{-\gamma\sqrt a}+\sqrt{C_0/\sqrt a}.
\]
If \(n/m^r\to\infty\), then \(k\sim n\) and \(a\to\infty\). The affinity of the complete pair laws is at most this observation affinity: use the conditional Jensen inequality for the square root with the full likelihood ratio \(dP/dQ\). Writing \(\mathcal H_T=\sum_{v\in T_n}\sqrt{P_{T,n}(v)U_{T,n}(v)}\), the complete affinity is \(\mathbb E_{\rm GW}[\sqrt{W_n}\mathcal H_T]\). For any \(\eta>0\),
\[
 \mathbb E_{\rm GW}\mathcal H_T
 \le \mathbb P_{\rm GW}(W_n<\eta)+\eta^{-1/2}
       \mathbb E_{\rm GW}[\sqrt{W_n}\mathcal H_T].
\]
Let \(n\to\infty\) then \(\eta\downarrow0\), using \(W_n\to W>0\). Since \(1-\|\cdot\|_{\rm TV}=\sum_v\min(P_{T,n}(v),U_{T,n}(v))\le\mathcal H_T\), this proves the lower side uniformly over policies.

## 3. Upper side: proportional short-frontier counts

For \(j<k\), take \(p_i=q_i\) using the local visible \(N_i'\). When \(k\) steps have been chosen, sample uniformly among the \(r\)-descendants of \(v_k\), all visible. The exact tree-conditional probability of \(v\) is
\[
 P_{T,n}(v)=\left(\prod_{j<k}\frac{N_{j+1}}{S_j}\right)\frac1{N_k}
 =\frac1{N_0}\prod_{j<k}\frac{N_j}{S_j}.
\]
Thus, with natural logarithms and relative entropy \(D(\cdot\|\cdot)\),
\[
 \mathbb E_{\rm GW}[W_nD(U_{T,n}\|P_{T,n})]
 =\mathbb E_{\rm GW}[W_r\log W_r]-\mathbb E_{\rm GW}[W_n\log W_n]
   +\sum_{j<k}\mathbb E_Q\log u_j .
 \tag{3}
\]
This is the expectation under \(Q\) of \(\log(U_{T,n}(v)/P_{T,n}(v))=\log(W_r/W_n)+\sum_{j<k}\log u_j\); use the initial tree truncation bias \(W_r\) and full tree bias \(W_n\). The first difference in (3) is nonpositive by convexity of \(x\log x\) and the population martingale. The conditional \(Q\)-mean of \(\log u_j\) is the ordinary \(\mathbb E[U_{N_j}\log U_{N_j}]\). The inequality \(\log x\le x-1\) and \(\mathbb E U_{N_j}=1\) bound this by \(\sigma^2/(m^2N_j)\). Using (1), the entire left side of (3) is at most \((\sigma^2/m^2)n m^{-r}\). Pinsker’s inequality on \(W_n\ge\eta\) and Cauchy–Schwarz bound the ordinary mean conditional TV by \(\mathbb P(W_n<\eta)+[(\sigma^2/(2m^2\eta))n m^{-r}]^{1/2}\). Let \(n\to\infty\) then \(\eta\downarrow0\) to conclude. This policy uses only the local forward truncations, regardless of the broader information allowed in the lower bound.
