# The isometric reflection threshold cannot be relaxed

**Theorem.** For every \(\varepsilon>0\) there is a separable Schur space \(X\) and a contractive projection \(P:X^{**}\to X\) with \(\|I-2P\|<1+\varepsilon\), but such that no finite \(C\) satisfies
\[
 d(\operatorname{clust}_{X^{**}}(x_n),X)
 \le C\,\operatorname{diam}(\operatorname{clust}_{X^{**}}(x_n))
 \tag{1}
\]
for all bounded sequences in \(X\). Here \(d\) on the left is the **infimum** of distances to \(X\). Both real and complex versions hold. Together with the sharp u-summand theorem for \(\|I-2P\|=1\), this gives an exact universal reflection-norm threshold; it is not a characterization of individual spaces above that threshold.

## 1. Alternating tests on a renormed \(\ell^1\)

Fix an integer \(k\ge1\) and \(0<\alpha\le1\). Let \(S_k\) be all \(\{-1,1\}\)-valued sequences with at most \(k\) sign changes, and \(\mathcal F_k\) those sequences together with all their finite prefix truncations (zero off the prefix). Give \(\ell^1\) the equivalent norm
\[
 \|a\|_{\alpha,k}=\max\left\{\alpha\|a\|_1,\ 
             \sup_{f\in\mathcal F_k}\left|\sum_{n\ge1}a_nf_n\right|\right\},
\]
and call the resulting space \(X_{\alpha,k}\). Its bidual is still \((\ell^\infty)^*=\mathrm{ba}\) as a vector space. Each \(\mu\in\mathrm{ba}\) splits as its atomic part \(a\in\ell^1\) and a remainder \(\mu_{\rm s}\) annihilating \(c_0\), with additive total-variation norms. This follows also by using finite disjoint subsets of \(\mathbb N\) to isolate the atoms in the definition of variation and then taking limits. Put \(b=\mu_{\rm s}(\mathbf 1)\).

The bidual norm is
\[
 \|\mu\|_{\alpha,k}^{**}
   =\max\left\{\alpha\|\mu\|_{\rm ba},\ \sup_{f\in\mathcal F_k}|\mu(f)|\right\}.
 \tag{2}
\]
To justify (2) beyond continuous evaluation on \(\ell^1\), note that \(\mathcal F_k\) is compact for coordinatewise convergence: \(S_k\) is closed in the sign cube, and truncation is a continuous map from \(S_k\times(\{0,1,\dots\}\cup\{\infty\})\), the second factor with its one-point compactification. Multiply its functions by unit scalars to get a compact balanced-by-phases set \(\mathcal H\) (in the real case the phases are \(\pm1\)). On uniformly bounded sequences, the coordinatewise topology is \(\sigma(\ell^\infty,\ell^1)\). The closed convex hull of \(\mathcal H\) consists of probability barycenters: if a net of convex combinations converges, take a subnet of its probability measures weakly converging on \(\mathcal H\), and evaluate continuous coordinate functions. Every such barycenter \(q(n)=\int h(n)\,d\nu(h)\) is in the convergent sequences, with \(q(\infty)=\int h(\infty)\,d\nu(h)\) by dominated convergence; the eventual-value map is measurable as the limit of coordinates. For every such \(h\), \(\mu(h)=\sum a_nh(n)+b h(\infty)\). Absolute summability and that limit identity show \(\mu(q)=\int\mu(h)\,d\nu(h)\). Finally, the dual ball is the weak-* closed convex hull of \(\alpha B_{\ell^\infty}\cup\mathcal H\), by the bipolar theorem applied to the given primal norm. It consists of the convex combinations of a point of \(\alpha B_{\ell^\infty}\) and a point of the compact convex barycenter set. Taking supremum of \(|\mu|\) over this description proves (2).

The projection \(P_{\rm a}\mu=a\) is contractive: \(\|a\|_1\le\|\mu\|_{\rm ba}\) and \(a(f)\) is the limit of \(\mu\) on the permitted finite truncations of \(f\). For the reflection \(J=2P_{\rm a}-I\), total variation is unchanged and the values on truncated tests are unchanged. For a full sign test \(f\in S_k\), \((J\mu)(f)=a(f)-bf(\infty)\) is the limit of \(\mu(g^{(N)})\), where \(g^{(N)}\) agrees with \(f\) through \(N\) and is its negative afterwards. Taking \(N\) after the last change, \(g^{(N)}\in S_{k+1}\).

Every \(g\in S_{k+1}\setminus S_k\) has \(k+2\) sign runs in order. For \(1\le i\le k+1\), let \(g_i\) be \(g\) with run \(i\) flipped, an element of \(S_k\); let \(g_0\) equal \(g\) with the final infinite run truncated away, an element of \(\mathcal F_k\). Pointwise, \(\sum_{i=1}^{k+1} g_i+2g_0=(k+1)g\). This and (2) give
\[
 \|I-2P_{\rm a}\|=\|J\|\le \frac{k+3}{k+1}.
 \tag{3}
\]
In fact equality holds for \(\alpha\le(k+1)/(k+3)\). Take \(a\) with alternating signs on its first \(k+1\) coordinates, each of modulus one, and zero thereafter. Add a singular probability mass of signed weight \(2\) with sign opposite to \(a_{k+1}\) (either sign is allowed). No full test of at most \(k\) changes matches all \(k+2\) alternating signs at these coordinates and the tail, and the same applies to its negative. Thus its absolute evaluation is at most \(k+1\), as is that of any truncation. A truncation matching all atoms attains \(k+1\) and the weighted total variation is no larger. After reflection the tail sign agrees with the final atom, so a full test of \(k\) changes attains \(k+3\).

For the sequence \(e_n\) in \(X_{\alpha,k}\), its weak-* cluster points \(\mu\) are singular probability functionals: they annihilate \(c_0\), have \(\mu(\mathbf1)=1\), and have usual norm one. They therefore agree on \(\mathcal F_k\). Even and odd cluster points differ by \(2\) on the classical \(1\)-bounded alternating test, so by (2) the cluster diameter is exactly \(2\alpha\). Every cluster point has distance exactly one to \(X_{\alpha,k}\): its own norm is one, and for any \(a\in\ell^1\) the constant test together with tests that are \(+1\) through \(N\) and \(-1\) thereafter show
\[
 \|\mu-a\|_{\alpha,k}^{**}\ge
 \max\left\{\left|1-\sum_n a_n\right|,\left|-1-\sum_n a_n\right|\right\}\ge1.
\]
The second expression follows by \(N\to\infty\) and uses \(k\ge1\).

## 2. Assemble one Schur counterexample for every prescribed threshold

Choose \(k\) such that \(2/(k+1)<\varepsilon\). Let \(\alpha_j\downarrow0\) with \(\alpha_j\le(k+1)/(k+3)\), and set \(X=(\bigoplus_j X_{\alpha_j,k})_{\ell^1}\). This countable sum is separable and Schur. Indeed each summand has the Schur property by equivalence to \(\ell^1\); a weakly null subsequence with norms bounded below would therefore admit a further subsequence with all but an arbitrarily small norm in successive disjoint finite coordinate blocks. Choosing a unit dual functional on each selected block norming its subsequence vector, and combining them into a single functional in the \(\ell^\infty\)-sum dual, contradicts weak convergence.

The bidual canonical \(\ell^1\)-sum of coordinate biduals \(Y=(\bigoplus_j X_{\alpha_j,k}^{**})_{\ell^1}\) is an L-summand in \(X^{**}\). Explicitly, for \(\Phi\in X^{**}\), its restrictions \(\Phi_j\) to individual dual coordinates have \(\sum_j\|\Phi_j\|\le\|\Phi\|\), tested on finitely many coordinates simultaneously. The residual \(R=\Phi-\sum_j\Phi_j\) annihilates finite-support dual vectors. The triangle inequality gives \(\|\Phi\|\le\sum_j\|\Phi_j\|+\|R\|\). For the reverse bound, start with a unit dual vector almost attaining \(\|R\|\) in real part, and change its first \(N\) coordinates to test the \(\Phi_j\)'s there almost optimally. This leaves \(R\) unchanged and costs at most \(\sum_{j>N}\|\Phi_j\|\) in the real part of the tail coordinate terms. Send \(N\to\infty\) and the testing error to zero.

Define \(P\) coordinatewise by \(P_{\rm a}\) on \(Y\) and zero on the L-complement. The additive norm proves \(P\) is contractive and \(\|I-2P\|=(k+3)/(k+1)<1+\varepsilon\), using \(-I\) on the complement. A sequence supported in a single coordinate summand has the same bidual cluster points under the natural embedding (all its dual restrictions extend); its distances to the large \(X\) equal distances to the coordinate \(X_{\alpha_j,k}\), by the contractive coordinate map and the isometric embedding. Putting \(e_n\) in coordinate \(j\) thus gives ratio \(1/(2\alpha_j)\) in (1), unbounded as \(j\to\infty\).

## 3. Scope and prior

Kalenda–Pfitzner–Špurný's [original Example 4, author PDF §§4–5](https://www.karlin.mff.cuni.cz/~spurny/doc/papers/wesecomfinal.pdf#page=6) already proves a separable, Schur, contractively complemented example failing (1); that part is prior. It supplies the premise of the construction here: the extra norm of a prefix-sensitive test is shared by the distant singular cluster points, while a small multiple of the \(\ell^1\) norm controls their mutual separation. The new feature is the explicit many-alternation test design, which allows the reflection norm to be arbitrarily close to \(1\) without restoring any finite constant. The exact isometric case, which the authors ask about in §5, is positive with coefficient \(1/2\) even for the supremum distance. This threshold is a companion to that answer, not a second claim about the original question. A targeted search found the original contractive-projection counterexample and qualitative u-summand results, but not the arbitrarily near-isometric reflection assertion.
