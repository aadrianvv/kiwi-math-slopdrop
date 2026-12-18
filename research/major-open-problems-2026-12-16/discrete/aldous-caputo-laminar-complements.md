# Caputo's hypergraph spectral-gap conjecture for laminar complements

Research draft, 18 December 2026.

**Theorem.** Let \(n\ge2\), with arbitrary nonnegative subset weights for uniformly shuffling subsets of \([n]\). If the complements of the positive-weight subsets form a laminar family (two of them are either disjoint or nested), the smallest eigenvalue in every nontrivial symmetric-group representation is at least the smallest one in the standard representation. In particular the interchange process and the single-particle walk have the same spectral gap whenever their support is connected. There is no restriction on the subset sizes, relative weights, laminar depth or branching.

This is an exact family of Caputo's [2010 hypergraph shuffles conjecture, as stated by Alon–Kozma–Puder 2025, Conjecture 1.2](https://arxiv.org/pdf/2311.02505#page=3); it is not the unrestricted conjecture. Theorem 1.3 and §7 of that work give common-core, tree-like and codimension-one ranges; [Bristiel–Caputo](https://arxiv.org/abs/2109.06009) give the symmetric mean-field range. Recent [Alon–Puder](https://arxiv.org/abs/2603.00353) and [Caputo–Quattropani–Sau](https://arxiv.org/abs/2609.10450) discuss related unitary and KMP spectral gaps. Laminarity here is of the **complements**, not the shuffling sets themselves. The two conditions are different; nested or disjoint subgroups for laminar shuffling sets would commute, whereas this proof handles noncommuting shuffles. Targeted searches for laminar or disjoint complements in these sources, the primary problem and the same comparison archives found no previous theorem with this scope.

## 1. Invariant spaces and exact disjoint correlations

Index the rates by complement \(T\), so \(w_T\) here is the rate of shuffling \(T^c\). For a real orthogonal representation \(\mathcal H\), let \(P(T)\) be the orthogonal projection onto \(W(T)=\mathrm{Fix}_{\mathcal H}(S_{T^c})\). The positive generator is \(\sum_T w_T(I-P(T))\), so we compare the norms of \(\sum_T w_TP(T)\) to its norm on the standard \(V=S^{(n-1,1)}\). Complements \(T=[n]\) (trivial update) can be dropped, and \(T=\varnothing\) contributes zero to this projection sum on all nontrivial irreps. All subsequent sets \(T\) are nonempty and proper. Nested \(T\subseteq A\) give \(W(T)\subseteq W(A)\). The argument below compares real irreps, which give all complex irreps by complexification.

When \(T_i,T_j\) are disjoint, the only possible overlap of \(W(T_i)\) and \(W(T_j)\) in an inner product passes through the two-block fixed spaces
\[
 L(T_i)=\mathrm{Fix}_{\mathcal H}(S_{T_i}\times S_{T_i^c}).
 \tag{1}
\]
Indeed \(W(T_j)\) is fixed by \(S_{T_i}\), which commutes with \(P(T_i)\), so \(W(T_i)\ominus L(T_i)\) is orthogonal to \(W(T_j)\). The same argument applies with \(i,j\) interchanged. By Young's rule for the permutation module on \(r\)-subsets, where \(r=|T|\), the space (1) is zero except in the two-row representations \(S^{(n-k,k)}\) with \(0\le k\le \min(r,n-r)\), where it is one-dimensional. Here \(k=0\) is the trivial representation and \(k=1\) is standard.

For \(1\le k\le n/2\) work in the standard harmonic \(k\)-subset model of \(S^{(n-k,k)}\): the kernel of the incidence sum down to \((k-1)\)-subsets. For completeness, the incidence sum is surjective in this range: if \(D_k\) sums extensions of a \((k-1)\)-subset and \(U_{k-1}=D_k^*\), then \(D_kU_{k-1}=U_{k-2}D_{k-1}+(n-2k+2)I\), by counting additions and removals. Young's rule on consecutive subset permutation modules then identifies the kernel. Use the counting-measure inner product in this model.

For \(k\le r\le n-k\), fix \(x_T\in L(T)\) so its value on a \(k\)-subset contained in \(T\) is \(1\). The value \(f_a\) on a \(k\)-subset meeting \(T\) in \(a\) places satisfies
\[
 (r-a) f_{a+1}+(n-r-k+1+a) f_a=0\qquad(0\le a<k).
\]
This constructs the invariant vector and gives \(f_0=(-1)^k(r)_{\downarrow k}/(n-r)_{\downarrow k}\), with \((r)_{\downarrow k}\) the falling factorial. Put
\[
 a_k(r)^2=\frac{(r)_{\downarrow k}}{(n-r)_{\downarrow k}},
 \qquad g_T=x_T/\|x_T\|.
\]
For disjoint active \(T_i,T_j\), averaging \(x_{T_j}\) into (1) for \(T_i\) scales \(x_{T_i}\) by \((-1)^k a_k(|T_j|)^2\), since the averaging preserves the value on the \(k\)-subsets contained in \(T_i\) for this input. The reverse calculation and normalization give
\[
 \langle g_{T_i},g_{T_j}\rangle=(-1)^k a_k(|T_i|)a_k(|T_j|).
 \tag{2}
\]
An inactive \(T_i\) (no line) has zero cross block. No simultaneous basis choices beyond the stipulated \(x_T\) are needed.

## 2. A disjoint-block comparison with arbitrary internal operators

Take pairwise disjoint nonempty proper sets \(T_i\). In the standard representation and in any fixed other irrep, suppose \(S_i\) are positive operators supported on \(W(T_i)\) (zero on its orthogonal complement). Their actual definitions can differ by representation; in §3 they will be precisely the recursively inherited weighted shuffles. Let \(\lambda>\max_i\|S_i\|\) in both representations. In a two-row level \(k\) with an active line define
\[
 u_i^{(k)}
 = a_k(|T_i|)^2
   \left\langle S_i(\lambda I-S_i)^{-1}g_{T_i},g_{T_i}\right\rangle .
 \tag{3}
\]
Set this to zero on inactive lines. The standard \(u_i^{(1)}\) is always defined.

Let \(J_i:W(T_i)\to\mathcal H\) be inclusion. The operator \(\sum_i S_i\) on \(\mathcal H\) and the Gram matrix of \([J_i S_i^{1/2}]_i\) have the same positive eigenvalues (in the Gram, \(S_i\) denotes its block restriction). Its diagonal blocks are \(S_i\). By (1)–(2), after congruence of \(\lambda I-\mathrm{Gram}\) by the block diagonal inverse square roots of \(\lambda I-S_i\), only one direction per active block can have an off-diagonal term. The scalar matrix on these directions has diagonal 1 and off-diagonal
\[
 -(-1)^k\sqrt{u_i^{(k)}u_j^{(k)}}.
 \tag{4}
\]
Directions corresponding to a zero \(u_i\) can simply be added as unit diagonal entries. In non-two-row irreps all off-diagonal blocks vanish.

**Disjoint-block lemma.** Suppose \(\sum_i S_i\preceq\lambda I\) on the standard representation. In another two-row representation \(k\ge2\), suppose for every active \(T_i\) that
\[
 u_i^{(k)}\le t_k(r_i)\,u_i^{(1)},\qquad
 r_i=|T_i|,\qquad
 t_k(r)=\frac{a_k(r)^2}{a_1(r)^2}
       =\prod_{j=1}^{k-1}\frac{r-j}{n-r-j}.
 \tag{5}
\]
Then the same norm comparison holds on that representation. On any non-two-row irrep it follows just from the individual bounds \(\|S_i\|<\lambda\).

Here is the scalar proof. Drop inactive indices (their standard matrix may be restricted to a principal submatrix). Write \(u_i=u_i^{(1)}\). If \(u_i=0\), (5) implies the target corresponding coordinate is zero; choose multiplier \(t_i=0\) there. Otherwise set \(t_i=u_i^{(k)}/u_i\), so \(0\le t_i\le t_k(r_i)\). Let \(\theta_i=t_i/(1+t_i)\).

We use two elementary consequences of disjointness. First,
\[
 \sum_i\theta_i\le1.
 \tag{6}
\]
For \(r\le n/2\), \(\theta_k(r):=t_k(r)/(1+t_k(r))\le(r-1)/(n-2)\le r/n\) (all but the first factor of \(t_k\) are at most 1). Also \(\theta_k(r)/r\) is nondecreasing on \(k\le r\le n/2\): for \(k=2\), \(\theta_k(r)=(r-1)/(n-2)\); for \(k\ge3\), the logarithmic derivative of \(\theta_k(r)\) is
\[
 \frac1{1+t_k(r)}\sum_{j=1}^{k-1}
 \left(\frac1{r-j}+\frac1{n-r-j}\right)\ \ge\ 1/r .
\]
If one \(r_0>n/2\), the sum of the other sizes is at most \(n-r_0\); apply this ratio monotonicity at \(n-r_0\) and use \(\theta_k(n-r_0)=1-\theta_k(r_0)\). Otherwise use the \(r_i/n\) bound. Second, if one \(t_0>1\), then all other \(t_i<1\) and
\[
 \sum_{i\ne0}\frac{t_i}{1-t_i}\le\frac1{t_0-1}.
 \tag{7}
\]
Indeed \(r_0>n/2\) and \(r_i\le n-r_0<n/2\) for \(i\ne0\). The function \([t_k(r)/(1-t_k(r))]/r\) is nondecreasing for \(r<n/2\), because \(t_k(r)/r\) and \(1/(1-t_k(r))\) are both nondecreasing there by the same derivative bound without the factor \(1/(1+t_k(r))\). Sum using \(\sum_{i\ne0}r_i\le n-r_0\) and \(t_k(n-r_0)=1/t_k(r_0)\). Equations (6)–(7) also hold if only one index remains.

The standard matrix (4) is \(I-\operatorname{diag}(u)+\sqrt u\sqrt u^{\mathsf T}\), where \(\sqrt u\) denotes the vector of square roots. If \(k\) is odd, the target matrix is its Schur product with the matrix having diagonal 1 and off-diagonal \(\sqrt{t_it_j}\). The multiplier is \(I-\operatorname{diag}(t)+\sqrt t\sqrt t^{\mathsf T}\), positive semidefinite when all \(t_i\le1\). When \(t_0>1\), the one-coordinate Schur complement is nonnegative precisely when (7) holds. Thus the Schur product theorem proves the odd case.

If \(k\) is even, the target matrix is \(I+\operatorname{diag}(t_i u_i)-\sqrt{tu}\sqrt{tu}^{\mathsf T}\). Its positive semidefiniteness is equivalent to
\[
 \sum_i \frac{t_i u_i}{1+t_i u_i}\le1 .
 \tag{8}
\]
If all \(u_i\le1\), (6) suffices. Otherwise at most one \(u_0>1\) by the \(2\times2\) principal minors of the standard matrix, and every other \(u_i<1\). Set \(z_i=u_i/(1-u_i)\) for \(i\ne0\), and \(z=\sum_{i\ne0}z_i\). If \(z=0\), (8) is immediate. Otherwise the standard Schur complement gives \(u_0\le1+1/z\). Hence
\[
 \frac{1}{1+t_0 u_0}\ge(1-\theta_0)\frac{z}{z+\theta_0},
 \qquad
 \sum_{i\ne0}\frac{t_i u_i}{1+t_i u_i}
 =\sum_{i\ne0}\theta_i\frac{z_i}{z_i+1-\theta_i}
 \le(1-\theta_0)\frac{z}{z+\theta_0}.
\]
The last bound uses \(z_i\le z\), \(1-\theta_i\ge\theta_0\), and \(\sum_{i\ne0}\theta_i\le1-\theta_0\) from (6). This proves (8), and the disjoint-block lemma is complete.

## 3. Induction over a laminar family by a virtual complementary block

For a node \(A\) of the laminar family, set \(S_A=\sum_{T\subseteq A}w_T P(T)\), summing just its supported descendants and itself. This operator is supported on \(W(A)\). We prove simultaneously:

1. The norm of \(S_A\) in every nontrivial irrep is bounded by its standard norm.
2. For every two-row level \(k\) with active \(A\), and every \(\lambda>\|S_A\|_{\mathrm{std}}\), the **unscaled** resolvents satisfy
\[
 \left\langle(\lambda I-S_A)^{-1}g_A,g_A\right\rangle_k
 \ \le\
 \left\langle(\lambda I-S_A)^{-1}g_A,g_A\right\rangle_{\mathrm{std}} .
 \tag{9}
\]
The same notation represents the stipulated normalized direction of the corresponding irrep. Subtracting the inverse-\(\lambda\) identity, (9) gives (5) for \(S_i=S_A,T_i=A\), since \(S_A(\lambda I-S_A)^{-1}=\lambda(\lambda I-S_A)^{-1}-I\).

Let \(A_1,\ldots,A_m\) be the maximal proper supported descendants of \(A\); they are disjoint. Denote by \(S=\sum_i S_{A_i}\) the sum without the node weight (zero for a leaf). For \(\lambda>\|S\|_{\rm std}\) each child has strictly smaller norm than \(\lambda\) in all representations, by positivity and the inductive norm comparison. Its resolvent comparison gives (5) whenever its line is active. Applying the disjoint-block lemma (or the zero off-diagonal argument in other irreps) shows \(\|S\|_k\le\|S\|_{\rm std}\). Adding \(w_A P(A)\) adds \(w_AI\) on \(W(A)\); if \(W(A)=0\) the target is simply zero. Since \(W(A)\) is nonzero on the standard representation, the norm comparison for \(S_A\) follows.

To prove (9), it suffices, by that same scalar shift on \(W(A)\), to prove it for \(S\) and \(\lambda>\|S\|_{\rm std}\). Add a **virtual complement** \(A^c\), disjoint from every child \(A_i\), with operator \(wP(A^c)\) on \(W(A^c)\). Its resolvent factor \(\langle wI(\lambda I-wI)^{-1}g,g\rangle=w/(\lambda-w)\) is identical on every active line for \(w<\lambda\), so it satisfies (5) exactly. Because \(P(A^c)\) averages over the permutations supported on \(A\) and commutes with \(P(A)\), its restriction to \(W(A)\) is the projection onto the two-block invariant line \(g_A\) in each representation under consideration. On \(W(A)^\perp\) the virtual operator is bounded by \(wI\), independently of \(S\).

In the standard representation write \(q=\langle(\lambda I-S)^{-1}g_A,g_A\rangle_{\rm std}>0\) and take \(w=(1-\varepsilon)/q\), \(0<\varepsilon<1\). Positivity of \(S\) gives \(q\ge1/\lambda\), so \(w<\lambda\). The rank-one condition on \(W(A)\) yields \(S+wP(A^c)\preceq\lambda I\) on the standard representation, including the orthogonal complement. The disjoint-block lemma applies to the child blocks and the virtual complement and yields this inequality in the target representation. Compress there to \(W(A)\) and apply the rank-one condition in reverse to obtain
\[
 w\left\langle(\lambda I-S)^{-1}g_A,g_A\right\rangle_k\le1.
\]
Let \(\varepsilon\downarrow0\) to obtain (9) for \(S\). This argument also covers a leaf (equivalently both resolvents are scalar there). The rank-one condition used twice is the elementary equivalence \(M-wgg^{\mathsf T}\succeq0\ \Longleftrightarrow\ w\langle M^{-1}g,g\rangle\le1\) for positive definite \(M\), by congruence.

Finally the maximal supported proper complements of the whole laminar family are disjoint. Apply the lemma to their \(S_A\)'s using (9), with \(\lambda\) arbitrarily above the standard norm of their global sum. This proves the asserted irrep comparison and the spectral-gap equality.