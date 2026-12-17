# Exact continuous reflected trace monotones in arbitrary quantum dimensions

Research draft, 17 December 2026. Independently checked research draft; priority remains provisional. This strengthens the analytic classification in the reflected trace note to all continuous functions. It is the same research package, not another claimed resolution of the known Rényi counterexamples.

For a finite bipartite quantum state \(\rho_{AB}\), let
\[
 R(\rho_{AB})=\operatorname{Tr}_{BB^*}
        |\sqrt{\rho_{AB}}\rangle\langle\sqrt{\rho_{AB}}|
\]
be the reflected state on \(AA^*\) from the canonical purification. Adopt the orientation that an admissible \(f\) has \(\operatorname{Tr} f(R(\rho))\) **increase** when the other system is processed.

**Theorem.** For a real function \(f\in C([0,1])\), the following are equivalent.

1. For all finite-dimensional quantum states and every quantum channel on \(B\), the reflected trace functional of \(f\) is admissible.
2. It is admissible under discarding a binary classical register \(C\), for all finite classical laws on \(A,B,C\).
3. There is a representation
\[
  f(t)=a_0+a_1t+\sum_{m\ge2} a_m t^m+H(t),\qquad 0\le t\le1,
\tag{1}
\]
where \(a_0,a_1\) are arbitrary real numbers, \(a_m\ge0\) for \(m\ge2\), \(\sum_{m\ge2}a_m<\infty\), and \(H\) is continuous and nondecreasing, identically zero on \([0,1/2]\).

The representation is unique. In particular every admissible spectral function agrees with an absolutely convergent nonnegative-coefficient series modulo an affine part on the entire lower half of the spectral interval. The only possible nonanalytic modification is a monotone function of the largest eigenvalue, supported strictly above the threshold where only one eigenvalue can contribute.

## 1. Integer moments and the largest eigenvalue suffice

\((1)\) of the theorem implies \((2)\). To prove \(3\Rightarrow1\), the established [Dutta–Faulkner integer-replica monotonicity, arXiv:1905.00577, Appendix B, equations (B.17)–(B.19)](https://arxiv.org/pdf/1905.00577) says precisely that the power sums \(\operatorname{Tr} R^m\) increase under a partial trace, for each integer \(m\ge2\). The same holds for a channel by Stinespring dilation: a local isometry and its conjugate act on \(B,B^*\) in the canonical purification, leaving the reflected state on \(AA^*\) unchanged. Termwise summation is justified by \(\sum a_m<\infty\) and \(\operatorname{Tr}R^m\le1\); affine terms remain constant.

Also \(\lambda_{\max}(R)=\lim_{m\to\infty}(\operatorname{Tr}R^m)^{1/m}\) increases, directly by the integer moment inequalities. Equivalently, the min-reflected entropy is monotone, for which [Burri, arXiv:2502.18433](https://arxiv.org/abs/2502.18433) gives an independent information-theoretic characterization. With \(H=0\) on \([0,1/2]\), a trace-one state can have at most one eigenvalue contributing to \(\operatorname{Tr} H(R)\), so this trace equals \(H(\lambda_{\max}(R))\) even when no eigenvalue exceeds \(1/2\). This proves sufficiency without any smoothness assumption. Uniqueness follows since two analytic parts agreeing on \([0,1/2]\) have the same coefficients, and then the two residuals agree.

## 2. Legitimate mollification and the path tests

Assume 2. For a (possibly subnormalized) classical law \(p\), use the Gram form \(G_{aa'}=\sum_{b,c}\sqrt{p(a,b,c)p(a',b,c)}\) before discarding \(C\), with the sum over \(b\) and the marginal probabilities afterwards. Its trace is the total mass. By giving a new \(A\)-label and its own \(B\)-label any missing mass, every such comparison of trace at most one is a consequence of the normalized one: this adds the same independent diagonal entry to both reflected matrices, and their additional zero eigenvalues contribute equally.

For \(n\) active \(A\)-labels, one may also add a scalar \(u I_n\) to both matrices by placing the mass \(u\) at each active \(A\)-label and a separate, new private \(B\)-label with \(C=0\). No off-diagonal entry changes before or after the marginal. Consequently, if a path comparison \(G,G+\delta(E_{1n}+E_{n1})\) has trace \(\tau<1-n\epsilon\), the translated comparisons with \(uI_n\) hold for every \(0<u<\epsilon\), using a dummy to fill any remaining mass. We may mollify \(f\) by setting
\[
 f_\epsilon(t)=\int_0^\epsilon f(t+u)\,\eta_\epsilon(u)\,du,
\]
where \(\eta_\epsilon\) is a nonnegative smooth unit-mass kernel compactly supported in \((0,\epsilon)\). This is smooth in a neighborhood of \([0,1-\epsilon)\) (extend \(f\) continuously outside \([0,1]\) if desired). It converges locally uniformly to \(f\) on \([0,1)\). The translated physical comparisons, integrated in \(u\), are thus comparisons for \(f_\epsilon\).

Write \(g_\epsilon=f_\epsilon'\). The finite-dimensional path test gives
\[
 g_\epsilon[x_0,\ldots,x_k]\ge0
 \quad\text{for } k\ge1,\ x_i\ge0,\quad
      \sum_{i=0}^k x_i<1-(k+1)\epsilon.
\tag{2}
\]
Here is the test explicitly. At positive \(x_i\) take the tridiagonal matrix \(D+eP\), with \(D=\operatorname{diag}(x_i)\) and \(P\) the path adjacency matrix. For small \(e>0\), it is a Gram from a valid subnormalized law: give the edge \(i,i+1\) its own \(B\)-label with the two probabilities \(e\) at \(C=0\), and fill the remaining diagonal masses by private labels. Set aside a tiny probability \(v>0\) at each endpoint in one further \(B\)-label but with different \(C\)-values. Before discarding, this still gives the same Gram; afterwards it adds \(v(E_{0k}+E_{k0})\). All original diagonal values are positive so choosing \(e\) first small and then \(v\downarrow0\) keeps the fill masses nonnegative. This is [Zhang's endpoint-merge mechanism](https://yuxuanzhang1995.github.io/assets/pdf/agentic/noninteger-reflected-entropy-counterexamples.pdf), now with variable positive path diagonals and trace budget.

The \((0,k)\) entry of \(g_\epsilon(D+eP)\) equals \(e^k g_\epsilon[x_0,\dots,x_k]+o(e^k)\). For polynomials this follows by counting walks with exactly \(k\) path steps and arbitrary diagonal stays. In general take a Hermite polynomial matching \(g_\epsilon\) through order \(k\) at the distinct diagonal values: eigenvalues move by \(O(e)\), so the functional-calculus error is \(o(e^k)\). A strictly negative divided difference would give negative derivative of \(\operatorname{Tr}f_\epsilon(D+eP+v(E_{0k}+E_{k0}))\) at \(v=0\), contrary to the mollified comparison just proved. Nodes with zero entries follow by continuity and the strict slack in (2). The dummy and all private labels preserve a binary discarded register.

## 3. Recovering a power series and a positive residual measure

Taking \(k+1=m\) equal positive nodes in (2) gives \(f_\epsilon^{(m)}(x)\ge0\) on \(0<x<1/m-\epsilon\) for every \(m\ge2\). Passing to distributional derivatives yields
\[
                   D^m f\ge0\quad\text{on }(0,1/m),
                   \qquad m\ge2.
\tag{3}
\]
In particular each such derivative is a locally finite positive measure. Given any integer \(N\ge2\), the use of (3) at order \(N+3\) shows that the continuous function \(f\) is \(C^{N+1}\) on \((0,1/(N+3))\). Indeed, locally a repeated primitive of a measure of order \(j\ge2\) is \(C^{j-2}\), as seen by integrating the kernel \((t-u)_+^{j-1}/(j-1)!\); the difference from \(f\) is a polynomial if its \(j\)th distributional derivative vanishes. By (3), on this interval the continuous derivatives \(f^{(j)}\), \(2\le j\le N\), are nonnegative and nondecreasing. Their finite limits at \(0^+\) exist. Boundedness of \(f''\) near zero gives a finite limit of \(f'\) by integration. Integrating each bounded continuous derivative up to zero and using the given continuity of \(f\) then gives a \(C^N\) extension at zero on a sufficiently small interval. Thus the right derivatives at zero of every finite order exist (the intervals of regularity may shrink with \(N\)). Set
\[
 b_j=\frac{f^{(j+1)}(0)}{j!},\qquad
 b_j^{(\epsilon)}=\frac{g_\epsilon^{(j)}(0)}{j!}.
\]
For \(j\ge1\), \(b_j\ge0\); \(b_0\) is unrestricted. For each fixed \(j\), \(b_j^{(\epsilon)}\to b_j\) by differentiating the mollification within the fixed neighborhood of the required finite differentiability.

Take in (2) \(n\) repeated zeros and a positive node \(t\), and let \(\epsilon\downarrow0\) with \(n\) fixed. The divided difference at those nodes gives
\[
 g_\epsilon(t)\ge\sum_{j=0}^{n-1} b_j^{(\epsilon)} t^j,
 \qquad\text{hence}\qquad
 Df\ge\left(\sum_{j=0}^{n-1}b_j t^j\right)dt
 \quad\text{on }(0,1).
\tag{4}
\]
The right inequality means domination as distributions; compactly supported tests are valid for all small enough \(\epsilon\). In particular \(Df-b_0\,dt\) is a positive locally finite measure. For any \(0<R<R'<1\), (4) integrated over \([R,R']\) gives
\[
 (R'-R)\sum_{j=1}^{n-1} b_j R^j
 \le f(R')-f(R)-b_0(R'-R).
\]
For instance, subtract the displayed polynomial primitive in (4): the remaining continuous function is nondecreasing, so its endpoint difference is nonnegative. Thus
\[
 B(t)=\sum_{j\ge0} b_j t^j
\]
converges on \(0\le t<1\) and locally uniformly there, and \(Df\ge B(t)\,dt\). Put \(F_0(t)=f(0)+\int_0^t B(z)\,dz\), \(H=f-F_0\) for \(0\le t<1\), and \(\mu=DH\) on \((0,1)\). Then \(\mu\) is a positive Radon measure, \(H\) is continuous nondecreasing, and \(H(0)=0\).

## 4. The residual measure cannot enter the lower half

For separated compact intervals \(I,J\subset(0,1)\) with \(\sup I<\inf J\) and \(\sup I+\sup J<1\), use (2) on \(n\) repeated zeros and \(x,y\), \(x\in I,y\in J\). After multiplying by \(y-x\) the sign condition is
\[
 y^{-n}\left(g_\epsilon(y)-\sum_{j<n}b_j^{(\epsilon)}y^j\right)
 \ \ge\
 x^{-n}\left(g_\epsilon(x)-\sum_{j<n}b_j^{(\epsilon)}x^j\right).
\tag{5}
\]
For fixed \(n\), the strict sum slack makes this valid uniformly on \(I,J\) once \(\epsilon\) is sufficiently small. Take nonnegative smooth tests \(\phi,\psi\) of integral one supported in the interiors of \(I,J\), respectively. Integrate (5) against \(\phi(x)\psi(y)\,dx\,dy\) and let \(\epsilon\downarrow0\). With \(T_n(z)=\sum_{j\ge n}b_j z^{j-n}\ge0\) for \(n\ge1\), the result is
\[
 \int \phi(x)x^{-n}\,d\mu(x)+\int\phi(x)T_n(x)\,dx
 \le
 \int \psi(y)y^{-n}\,d\mu(y)+\int\psi(y)T_n(y)\,dy .
\]
Choose \(R\in(\sup J,1)\). Then \(T_n(y)\le R^{-n}\sum_{j\ge1}b_j R^j\) on \(J\). Dropping the nonnegative \(I\)-tail and multiplying by \((\sup I)^n\) gives
\[
 \int\phi\,d\mu
 \le
 \left(\frac{\sup I}{\inf J}\right)^n\int\psi\,d\mu
  +\left(\frac{\sup I}{R}\right)^n\sum_{j\ge1}b_j R^j .
\]
Both terms tend to zero. Every sufficiently small interval in \((0,1/2)\) admits such a later \(J\), so \(\mu=0\) on \((0,1/2)\). Therefore \(H\equiv0\) on \([0,1/2]\), by continuity and its value at zero. This argument also rules out singular residual measure there; no absolute-continuity assumption on \(f\) was made.

Finally \(H\ge0\) on \([0,1)\), so \(F_0(t)\le f(t)\) while \(f\) is bounded at one. As the nonlinear coefficients of \(F_0\) are \(a_m=b_{m-1}/m\ge0\), monotone convergence at \(t=1\) gives \(\sum_{m\ge2}a_m<\infty\). Thus \(F_0\) extends continuously to one, and so does its nondecreasing residual \(H=f-F_0\), giving exactly (1).

## Priority boundary

The known power laws are [Dutta–Faulkner](https://arxiv.org/abs/1905.00577) for integers, [Hayden–Lemm–Sorce](https://arxiv.org/abs/2302.10208) for the failure at \(0<\alpha<2\), and [Yuxuan Zhang](https://yuxuanzhang1995.github.io/agentic-research/noninteger-reflected-entropy-counterexamples/) for the failure at every finite noninteger \(\alpha>1\). The path and endpoint merge in §2 build on Zhang and are not new at pure power orders. The distinct result is the full **continuous** spectral-functional cone (with no regularity requirement at zero and arbitrary continuous singular monotone residual above the sharp half threshold), including the exact equivalence between classical tests and general quantum admissibility. Searches for reflected trace functionals, all spectral monotones, divided differences, and positive coefficient combinations located no exact classification, but that is not a novelty certification.
