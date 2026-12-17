# Sharp quantitative Helly exponent uniform over deleted affine sublattices

17 December 2026. Companion to the midpoint-graph result. Let \(d,k\ge1\). Let \(L_i=t_i+M_i\subset\mathbb Z^d\) be \(k\) affine sublattices (subgroups \(M_i\) of arbitrary rank, including zero), and put \(S=\mathbb Z^d\setminus\bigcup_i L_i\). For \(p\ge0\), \(c(S,p)\) is the least number of members required to preserve the same \(p\) common \(S\)-points of a finite convex family whose full intersection has exactly \(p\). Equivalently one preserves the count \(p\), since the subfamily's intersection contains the original intersection. Impossible instances are harmless. Let \(H_S(p+1)\) be the threshold version: to certify at most \(p\) common \(S\)-points one needs a subfamily of at most \(H_S(p+1)\) members.

**Theorem.** Put \(\alpha=(d-1)/(d+1)\). With a constant \(C_d\) depending only on \(d\),
\[
 c(S,p)\ \le\ H_S(p+1)\ \le\ (2^k+1)^d C_d(2^k p+2)^\alpha. \tag{1}
\]
In particular the supremum over the deleted cosets is of order \((p+1)^\alpha\) for each fixed \(d,k\), even if the lower-bound supremum uses distinct full-rank sublattices. The assertion does not optimize the dependence on \(d,k\). It applies to every lattice of rank \(d\) after affine change of coordinates on its span; more generally use the lattice's rank in place of the ambient dimension, by intersecting the convex sets with that span.

## 1. A classical short-ray sieve

For each \(x\in S\) and \(u\in\mathbb Z^d\setminus\{0\}\), there is \(q\in\{1,\ldots,2^k\}\) with \(x+qu\in S\).

Indeed the set of \(q\in\mathbb Z\) such that \(x+qu\in L_i\) is empty or a coset of the subgroup \(\{h\in\mathbb Z:hu\in M_i\}\). Thus it is empty, a singleton or a congruence class. None contains 0. Replace a singleton \(\{t_0\}\), \(t_0\ne0\), by the residue class of \(t_0\) modulo \(n>|t_0|\), which still excludes 0. Discard empty sets. The claim follows from the Crittenden–Vanden Eynden covering theorem, *Any n arithmetic progressions covering the first \(2^n\) integers cover all integers*, Proc. Amer. Math. Soc. 24 (1970), 475–481, [DOI](https://doi.org/10.1090/S0002-9939-1970-0258719-2) (related work of Selfridge; for exponential forms see Sun, [arXiv:math/0402289](https://arxiv.org/abs/math/0402289)).

For a direct proof, for the \(i\)-th remaining congruence \(a_i\bmod n_i\) let \(\zeta_i=\exp(2\pi\mathrm i/n_i)\). The product \(F(q)=\prod_i(\zeta_i^q-\zeta_i^{a_i})\) is nonzero at 0. Expanding and merging equal bases gives \(F(q)=\sum_{j=1}^N b_j z_j^q\) with distinct nonzero \(z_j\), \(N\le2^k\). Vanishing at \(q=1,\ldots,N\) would force all coefficients to vanish by the Vandermonde matrix (factor \(z_j\) from column \(j\)), a contradiction. The scale \(2^k\) is sharp for this ray lemma, as the classes \(2^j\bmod 2^{j+1}\) for \(0\le j<k\) cover \(1,\ldots,2^k-1\) but miss 0 and \(2^k\). No covering-system novelty is claimed.

## 2. A coarse-lattice transfer

Use the notation \(g(S,l)\) for the supremum of vertex numbers of polytopes \(P\) with vertices in \(S\) and exactly \(l\) nonvertex \(S\)-points. All nonvertices count, including those on the boundary. By Theorem 2 and (7) of Averkov–González Merino–Henze–Paschke–Weltge, [*Tight bounds on discrete quantitative Helly numbers*](https://arxiv.org/abs/1602.07839),
\[
 g(S,p)\le c(S,p)\le \max_{0\le l\le p}g(S,l).
\]
Moreover \(H_S(p+1)\le\max_{0\le q\le p}c(S,q)\le\max_{0\le l\le p}g(S,l)\): for a family with at most \(p\) common \(S\)-points, preserve its actual count \(q\) using \(c(S,q)\) members. No equality for the threshold definition is needed.
Precisely, \(c(S,p)\) is the maximum of \(g(S,l)+l-p\) over \(0\le l\le p\) for which it is nonnegative, with the usual convention for impossible instances. That theorem works for every discrete \(S\); in the paper such polytopes are not required to be full dimensional. The lattice upper bound in their Theorem 4, combined with Doignon's \(p=0\) case, gives \(g(\mathbb Z^d,l)\le C_d(l+1)^\alpha\) uniformly over \(l\ge0\).

Now let \(P\) have vertex set \(V\subset S\) and at most \(p\) nonvertex \(S\)-points. Put \(m=2^k+1\). Partition \(V\) by the \(m^d\) residue classes modulo \(m\mathbb Z^d\). For each nonempty class \(V_\rho\), choose a fixed anchor \(x\in V_\rho\) and put \(P_\rho=\operatorname{conv}(V_\rho)\). All its given points are vertices, as they were extreme in \(P\). Every lattice point \(z\in P_\rho\cap(x+m\mathbb Z^d)\), \(z\ne x\), has a nonzero integral direction \(u=(z-x)/m\). By §1 some
\[
 x+q u=(1-q/m)x+(q/m)z,\qquad 1\le q\le 2^k,
\]
belongs to \(S\). It lies strictly on the segment from \(x\) to \(z\) and hence is a **nonvertex of \(P\)**; therefore it is among the at most \(p\) designated nonvertices. Select the least such \(q\). For fixed \(q\) this is an injective function of \(z\); altogether the pair of \(q\) and the image is an injection into a set of at most \(2^k p\) pairs. Thus \(P_\rho\) contains at most \(1+2^kp\) points of the coarse affine lattice, counting \(x\).

Translation and scaling \((P_\rho-x)/m\) is a lattice polytope with at most \(1+2^kp\) lattice points in total, hence at most this many nonvertices; apply the lattice bound to the actual nonvertex count. It gives \(|V_\rho|\le C_d(2^k p+2)^\alpha\). Summing over the residue classes proves (1).

## 3. Sharpness and prior scope

For the lower exponent take \(L_1=2\mathbb Z\times\mathbb Z^{d-1}\), and if \(k>1\) take \(L_i=2i\mathbb Z\times\mathbb Z^{d-1}\) for \(2\le i\le k\). The distinct additional deleted sublattices are contained in \(L_1\), so \(S=(1+2\mathbb Z)\times\mathbb Z^{d-1}\) is affinely equivalent to the integer lattice. Thus \(c(S,p)=c(\mathbb Z^d,p)\); Theorem 4 of Averkov et al. gives matching \(\Theta_d((p+1)^\alpha)\) (constant order in dimension 1). The threshold variant is no smaller, and has the same upper bound.

De Loera–La Haye–Rolnick–Soberón, [*Quantitative Tverberg theorems over lattices and other discrete sets*](https://arxiv.org/abs/1603.05525), Theorem 1.6, treated differences of sublattices using a ray argument after a pigeonhole step at a scale depending on \(p\). Averkov et al. Theorem 3 also gives a linear bound in \(p\) for all discrete \(S\) with finite Helly number. The distinction here is that a **fixed coarse lattice** transfers the optimal lattice power to this full family, uniformly in the sublattice ranks, translations and indices. A finite union-of-cosets decomposition can yield constants depending on the periods in the full-rank periodic case; it does not supply the uniform claim. The general sublinearity question for arbitrary discrete \(S\) of finite Helly number is not addressed.