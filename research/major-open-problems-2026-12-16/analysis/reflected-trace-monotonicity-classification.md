# Classification of spectral trace monotones for reflected states

Research draft, 17 December 2026. Independently checked research draft; priority remains provisional. The existence of counterexamples for every finite noninteger Rényi order greater than one is prior work and is not reclaimed here.

Write \(X(\rho_{AB})=\operatorname{Tr}_{BB^*}|\sqrt{\rho_{AB}}\rangle\langle\sqrt{\rho_{AB}}|\) for the reflected density operator on \(AA^*\), using the canonical conjugate copies. For a real function \(f:[0,1]\to\mathbb R\), adopt the following orientation: \(f\) is admissible if \(\operatorname{Tr} f(X)\) **increases** upon applying a channel on \(B\). Thus for \(\alpha>1\), admissibility of \(f(t)=t^\alpha\) means that the reflected Rényi entropy of order \(\alpha\) decreases.

**Theorem A (exact finite-alphabet criterion).** Fix \(d\ge2\) and \(f\in C([0,1])\cap C^d((0,1))\), and set \(g=f'\). The following are equivalent:

1. \(f\) is admissible on all finite-dimensional classical–quantum states with \(A\) classical on \(d\) labels, for all quantum channels on the other subsystem.
2. It is admissible under discarding a binary register \(C\) for all classical probability distributions on \(d\times d\times2\) labels \((A,B,C)\).
3. For each \(1\le k\le d-1\), all the divided differences \(g[x_0,\dots,x_k]\) are nonnegative on positive nodes satisfying
\[
  \sum_{i=0}^k x_i<1 \quad(k+1<d),\qquad
  \sum_{i=0}^k x_i=1 \quad(k+1=d).
\tag{1}
\]
Repeated nodes use continuous divided differences. In particular at equal nodes the divided difference is \(g^{(k)}(x)/k!\).

**Theorem B (fully quantum analytic classification).** Let \(f(t)=\sum_{m\ge0}a_m t^m\) with real coefficients and \(\sum_m |a_m|<\infty\). It is admissible for all finite-dimensional quantum states and all channels on the second subsystem if and only if \(a_m\ge0\) for every \(m\ge2\). There is no condition on the affine part. The same answer holds if one tests only classical probability distributions and discarding a binary register, allowing the other dimensions to vary.

**Exact dimension corollary.** For finite \(\alpha>1\), reflected Rényi entropy on classical–quantum states with \(d\) classical labels is nonincreasing under channels on the quantum part exactly when \(\alpha\in\{2,3,\ldots\}\) or \(\alpha\ge d-1\). For noninteger \(\alpha>1\), the least possible number of \(A\)-labels in a classical counterexample is \(n=\lfloor\alpha\rfloor+2\), and \(n\times n\times2\) realizes it. For \(0<\alpha\le1\) the least such number is 3, with \(3\times3\times2\) sufficient. In each case the displayed size also minimizes \(\max(|A|,|B|)\) among classical counterexamples, where B denotes the retained alphabet and C is the separate discarded register. We do not assert the separate smallest possible \(B\)-alphabet without a bound on \(A\), nor a corresponding fixed dimension result for nonclassical \(A\).

## 1. Quantum and classical comparison at a fixed classical alphabet

For \(\rho_{AB}=\sum_i p_i|i\rangle\langle i|\otimes\rho_i\) classical on \(A\), its reflected matrix is supported on \(\{|ii\rangle\}\) and in that basis is the real Gram matrix
\[
  X_{ij}=\sqrt{p_ip_j}\operatorname{Tr}(\sqrt{\rho_i}\sqrt{\rho_j}).
\tag{2}
\]
Indeed \(|\sqrt{\rho}\rangle=\sum_i \sqrt{p_i}|ii\rangle|\sqrt{\rho_i}\rangle\). A zero \(p_i\) is interpreted as a zero term. Each affinity \(\operatorname{Tr}(\sqrt{\rho_i}\sqrt{\rho_j})\) is real and nonnegative. It increases under a channel applied to both states, by [Lieb's joint concavity theorem](https://doi.org/10.1016/0001-8708(73)90011-X): the affinity is invariant under a common isometric embedding, and applying joint concavity after twirling the discarded system gives the inequality for partial trace. More explicitly, on the finite discarded space of dimension \(h\) the common twirl sends \(\tau\) to \((\operatorname{Tr}_C\tau)\otimes I_h/h\), with no effect from the normalized identity factor on the resulting affinity. Isometries followed by partial traces realize channels. The reflected matrices \(X,Y\) before and after the channel are consequently positive semidefinite and entrywise nonnegative (doubly nonnegative, or DNN), with \(X\le Y\) entrywise and equal diagonals and trace one. Their full \(d^2\)-dimensional reflected matrices have \(d^2-d\) additional zero eigenvalues, whose trace contributions cancel.

Assume (1). For positive definite DNN \(M\) of trace one, sort its eigenvalues \(0<\lambda_1\le\cdots\le\lambda_d<1\). The Newton interpolation formula for \(g(M)\) has constant term \(g(\lambda_1)I\) and terms
\[
  g[\lambda_1,\ldots,\lambda_{k+1}]\,
       \prod_{j=1}^k(M-\lambda_j I), \qquad 1\le k\le d-1.
\tag{3}
\]
The product matrices are entrywise nonnegative by the Micchelli–Willoughby Newton-basis theorem; see [Guillot–Khare–Rajaratnam, arXiv:1303.4701v2, Theorem 2.1 and (2.2)](https://arxiv.org/pdf/1303.4701). This theorem concerns ordinary spectral products, not entrywise powers. Formula (3) works also for repeated eigenvalues by Hermite interpolation; the polynomial has the required value at each eigenvalue. Each divided difference appearing in (3) meets (1), so every off-diagonal entry of \(g(M)\) is nonnegative. No condition on the diagonal of \(g(M)\) is needed.

For \(X,Y\) positive definite as above, put \(M_t=(1-t)X+tY\). The trace derivative is
\[
  \frac{d}{dt}\operatorname{Tr} f(M_t)
      =\operatorname{Tr}\big(g(M_t)(Y-X)\big)\ge0,
\]
because \(Y-X\) has zero diagonal and nonnegative off-diagonal entries. For singular \(X\) or \(Y\), apply the same comparison to \((1-\eta)X+\eta I/d\) and \((1-\eta)Y+\eta I/d\), and let \(\eta\downarrow0\) by continuity on \([0,1]\). This proves \(3\Rightarrow1\). The implication \(1\Rightarrow2\) is immediate.

## 2. Negative divided differences give actual probability laws

Suppose \(g[x_0,\ldots,x_k]<0\) on a tuple satisfying (1). Let \(D=\operatorname{diag}(x_0,\dots,x_k)\) and let \(P\) be the adjacency matrix of the path \(0,1,\dots,k\). For small \(\epsilon>0\),
\[
  g(D+\epsilon P)_{0k}
      =\epsilon^k g[x_0,\ldots,x_k]+o(\epsilon^k)<0.
\tag{4}
\]
To see this for a polynomial \(g(t)=t^m\), expand the matrix power into walks. A term from vertex 0 to vertex \(k\) requires at least \(k\) uses of \(P\); with exactly \(k\) there is one forward path, and the stationary steps at its vertices give the complete homogeneous polynomial of degree \(m-k\) in the \(x_i\). This is the \(k\)th divided difference of \(t^m\) (and is zero for \(m<k\)). For a general \(g\in C^{d-1}((0,1))\), take a Hermite polynomial matching \(g\) and derivatives through order \(k\) at each distinct \(x_i\). Its divided difference on the tuple matches that of \(g\). Each eigenvalue of \(D+\epsilon P\) is within \(O(\epsilon)\) of the spectrum of \(D\) by Weyl's bound, so the operator functional-calculus error for this polynomial is \(o(\epsilon^k)\). This proves (4), with no distinct-node assumption.

If \(k+1<d\), add \(d-k-1\) independent positive diagonal entries whose sum fills out the trace to one. If \(k+1=d\), add none. Write \(G\) for this block diagonal extension of \(D+\epsilon P\), positive definite for sufficiently small \(\epsilon\). Since \(\operatorname{Tr} f(G+u(E_{0k}+E_{k0}))\) has derivative \(2g(G)_{0k}<0\) at \(u=0\), it is strictly less than \(\operatorname{Tr} f(G)\) for all sufficiently small \(u>0\).

Here these two matrices genuinely arise from one state and its marginal, with \(d\) labels for \(B\). For each of the \(k\) path edges, assign a separate \(B\)-label, put its two positive probabilities at \(C=0\), and take their values to be \(\ell_i\) at \(A=i\) and \(\epsilon^2/\ell_i\) at \(A=i+1\), for \(0\le i<k\). Choose a small \(\delta>0\) and recursively set
\[
 \ell_0=x_0-\delta,\qquad
 \ell_i=x_i-\epsilon^2/\ell_{i-1}\quad(1\le i<k).
\]
Choose \(\epsilon\) sufficiently small first, so that for \(\delta\) in an initial interval all \(\ell_i\) are positive and \(r=x_k-\epsilon^2/\ell_{k-1}>0\). This follows by continuity from \(\epsilon=\delta=0\), where all \(x_i>0\). At one further \(B\)-label put probability \(\delta\) at \((A,C)=(0,0)\), and \(r\) at \((k,1)\). Each added dummy diagonal entry, if any, has a private \(B\)-label and \(C=0\). There are \(k+1+(d-k-1)=d\) labels. All unspecified probabilities are zero, and the \(A\)-marginals are exactly the diagonal entries of \(G\), so the total mass is one.

For a classical state the reflected matrix on \(\{|aa\rangle\}\) is the Gram of the row vectors with entries \(\sqrt{p(a,b,c)}\). Thus before discarding \(C\) it is \(G\), by the edge products and the distinct \(C\)-coordinates at the shared \(B\)-label. After discarding \(C\) it is \(G+\sqrt{\delta r}(E_{0k}+E_{k0})\), since that shared label now supplies the one added off-diagonal entry and its transpose. This also works for \(k=1\), when it adds to the existing off-diagonal. Taking \(\delta\downarrow0\) with \(\epsilon\) fixed gives positive \(u=\sqrt{\delta r}\) arbitrarily close to zero. This disproves admissibility in 2 if (1) fails, completing Theorem A.

## 3. Analytic functionals for arbitrary quantum systems

For all integer \(m\ge2\), the quantum reflected moment \(\operatorname{Tr}(X^m)\) increases under partial trace on \(B\), by [Dutta–Faulkner, arXiv:1905.00577, Appendix B, equations (B.17)–(B.19)](https://arxiv.org/pdf/1905.00577). It increases under a channel as well since an isometry on \(B\) leaves the reflected state on \(AA^*\) unchanged (the purification transforms by the isometry and its conjugate on the two B copies), and a finite channel is an isometry followed by a partial trace. Thus \(a_m\ge0\) for \(m\ge2\) suffices for Theorem B by termwise summation; the two affine terms contribute the same trace/dimension values on both sides. Convergence is absolute because the power series converges absolutely at one and \(\operatorname{Tr}X^m\le1\) for \(m\ge1\).

Conversely, test the classical cases of Theorem A. For each \(m\ge2\) take \(k=m-1\), \(d=m+1\), and all \(k+1\) nodes equal to \(x\), with \(0<x<1/m\). The condition forces \(f^{(m)}(x)\ge0\). Taking \(x\downarrow0\) in the power series gives \(m!a_m\ge0\). Hence no negative nonlinear coefficient is admissible, even under the classical binary-discard tests.

## 4. Rényi cases and priority boundaries

For \(\alpha>1\) take \(f(t)=t^\alpha\). For positive integer \(\alpha\), all divided differences of \(g(t)=\alpha t^{\alpha-1}\) are nonnegative. For noninteger \(\alpha>1\), the derivatives \(g^{(k)}(x)\) are nonnegative for \(k\le\lfloor\alpha\rfloor\) and strictly negative for \(k=\lfloor\alpha\rfloor+1\) on positive \(x\). The mean value formula for divided differences gives the positive side in (1), and testing equal nodes \(x=1/n\) at \(d=n=\lfloor\alpha\rfloor+2\) gives the counterexample. Adding unused \(A\)-labels extends a counterexample to every larger \(d\). For \(0<\alpha<1\), take \(f(t)=-t^\alpha\); for the von Neumann order \(\alpha=1\), take \(f(t)=t\log t\), continuously extended at zero. In both cases \(g'>0\), \(g''<0\), so \(d=2\) is admissible and \(d=3\) fails. The \(d=1\) case is trivial. The infinity order is not needed for the theorem; for CQ states it is monotone directly by the Perron variational bound under entrywise increase of a nonnegative Gram.

[Hayden–Lemm–Sorce, arXiv:2302.10208v2](https://arxiv.org/abs/2302.10208) gave classical failures for all \(0<\alpha<2\) and left the noninteger orders above two open at the time. [Yuxuan Zhang, 22 October 2026, Theorem 1.1 and Lemma 2.1](https://yuxuanzhang1995.github.io/assets/pdf/agentic/noninteger-reflected-entropy-counterexamples.pdf) already settles all noninteger \(\alpha>1\), uses the same path mechanism and binary endpoint merging, and realizes \(\lfloor\alpha\rfloor+2\) first labels with twice as many second labels. The distinct claims here are the constrained divided-difference characterization for general trace functions in fixed classical dimension (including CQ data under all channels), exact dimensional lower bounds and smaller simultaneous alphabets, and the fully quantum analytic classification. Micchelli–Willoughby supplies the established matrix Newton-basis positivity, and Dutta–Faulkner the established integer quantum moments; neither is claimed new. Targeted searches for reflected trace functionals, divided differences, fixed-dimensional critical orders, and signed analytic combinations found no direct match for these classifiers; priority remains provisional.
