# Continuity in the Riesz exponent under local capacitary thickness

17 December 2026. Research draft, independently proof-checked.

This proves Clark–Laugesen's smooth-boundary continuity conjecture ([arXiv:2406.10781](https://arxiv.org/pdf/2406.10781#page=5), p.5, following Theorem 1.3; Analysis and Mathematical Physics 15 (2025), 4, [DOI](https://doi.org/10.1007/s13324-024-01000-2)). The proof in fact applies to compact sets with very weak pointwise local capacity thickness. It does not assume that the equilibrium measure itself possesses any stronger energy. The Pólya–Szegő capacity-ratio conjecture and the isodiametric Riesz-capacity problem are different questions.

For a compact \(K\subset\mathbb R^n\) and a probability measure \(\mu\) on it, write
\[
 I_s(\mu)=\iint |x-y|^{-s}\,d\mu(x)d\mu(y)\ (s>0),\quad
 I_0(\mu)=\iint\log(1/|x-y|)\,d\mu(x)d\mu(y).
\]
Set \(V_s(K)=\inf_{\mu\in{\cal P}(K)} I_s(\mu)\), and use length normalization \(C_s(K)=V_s(K)^{-1/s}\) for \(s>0\), \(C_0(K)=\exp(-V_0(K))\). All assertions are for nonempty K; zero capacity is allowed. For \(s<0\) the convention is \(C_s(K)=(\sup_\mu\iint|x-y|^{|s|}\,d\mu d\mu)^{1/|s|}\).

**Theorem.** Fix \(0\le p<n\). Let \(\mu\) be any probability measure on K of finite p-energy. Suppose that for \(\mu\)-almost every x there exist \(q_x\in(p,n),c_x>0,r_x>0\) such that
\[
 C_{q_x}(K\cap \overline B(x,2^{-j}))\ \ge\ c_x2^{-j}
 \qquad\text{for every integer }j\text{ with }2^{-j}<r_x. \tag{1}
\]
There are probability measures on K with finite energy at some exponent strictly larger than p, converging weakly to \(\mu\) and with p-energies converging to \(I_p(\mu)\). The stronger exponent may depend on the approximant. If (1) holds almost everywhere for the p-equilibrium measure, then \(s\mapsto C_s(K)\) is right-continuous at p, and the equilibrium measures converge weakly as \(s\downarrow p\). In particular, continuity in the exponent holds for the closure of every bounded Lipschitz domain and for every compact d-Ahlfors regular set with \(d>0\), with right weak continuity of equilibrium measures at every \(0\le p<d\) (take d=n for a domain). A compact smooth embedded positive-dimensional manifold, with or without boundary, is included in the latter statement.

## 1. Finite local replacement and the near-diagonal bound

First suppose \(\mu\) is carried by a compact set \(F\subseteq K\) on which a common \(q>p\) and \(c>0\) work in (1) for all small dyadic radii. Rescale K to diameter at most 1/2; equivalently one can use all dyadic radii in the rescaled length units, or take the scaled original dyadic sequence. Both energies and the thickness property transform by the stated length normalization (the logarithmic energy is changed by a constant). We can thus treat \(I_0\) as an integral of a nonnegative kernel.

At a small dyadic r, choose finitely many \(x_i\in F\) whose closed r-balls cover F. Partition F measurably into nearest-center cells \(A_i\), breaking ties by their indices. Pick a probability \(\lambda_i\) on \(K\cap\overline B(x_i,r)\) with \(I_q(\lambda_i)\le Lr^{-q}\) for a fixed L independent of r,i; for example \(L=2c^{-q}\) suffices. The probability \(\nu_r=\sum_i\mu(A_i)\lambda_i\) moves \(\mu\) by at most \(2r\). All q-mutual energies of the \(\lambda_i\)'s are finite by Cauchy–Schwarz for the positive-definite Riesz kernel (the Gaussian representation of \( |z|^{-q}\) proves the positive-semidefinite energy form, or use its Fourier representation). Thus \(I_q(\nu_r)<\infty\).

For fixed \(x\in A_i,y\in A_j\), let \(J_r(x,y)=I_p(\lambda_i,\lambda_j)\) denote their mutual interaction. If \(|x-y|>8r\), then all moved distances are at least \(|x-y|/2\), and hence \(J_r(x,y)\le 2^p|x-y|^{-p}\) for p>0 or \(J_r(x,y)\le\log(1/|x-y|)+\log 2\) for p=0. For p>0 and \(0<|x-y|\le8r\), positive-definiteness and monotonicity of probability L-s norms give
\[
 J_r(x,y)\le \sqrt{I_p(\lambda_i)I_p(\lambda_j)}
 \le L^{p/q}r^{-p}\le 8^pL^{p/q}|x-y|^{-p}. \tag{2}
\]
For p=0, Jensen gives \(I_0(\lambda_i)\le q^{-1}\log I_q(\lambda_i)\le\log(1/r)+q^{-1}\log L\). The logarithmic energy is nonnegative on signed zero-mass measures with finite mutual logarithmic interactions. Indeed apply the Gaussian positive-definite kernel to a signed zero-mass \(\eta\) and integrate it over bounded t-intervals with \(dt/(2t)\); the constant \(e^{-t}\) cancels, and the identity
\[
 \log(1/a)=\tfrac12\int_0^\infty (e^{-ta^2}-e^{-t})\,\frac{dt}{t}
\]
for \(0<a\le1\) permits passage to the limit by monotone convergence on each of the positive product components of \(\eta\otimes\eta\). Here all mutual I_0 are finite, from their finite \(I_q\) and \(\log(1/a)\le a^{-q}/q\). Apply this to \(\eta=\lambda_i-\lambda_j\); it shows that the mutual I_0 is at most the average of their self I_0. For \(|x-y|\le8r\) this gives \(J_r\le\log(1/|x-y|)+\log8+q^{-1}\log L\).

Finite p-energy implies there are no atoms. For each x≠y, \(J_r(x,y)\to |x-y|^{-p}\), or the logarithmic kernel, because both displacements are at most \(2r\). The preceding bounds give an integrable dominating function against \(\mu\otimes\mu\). By dominated convergence, \(I_p(\nu_r)=\iint J_r\,d\mu d\mu\to I_p(\mu)\). The same displacement bound yields weak convergence.

## 2. Pointwise hypotheses and passage to capacities

For fixed rational \(q\in(p,n)\) and integer \(m\ge1\), the set
\[
 F_{q,m}=\bigcap_{j\ge m}\{x\in K:C_q(K\cap \overline B(x,2^{-j}))\ge 2^{-j}/m\}
\]
is closed. In fact the local capacity at fixed radius is upper semicontinuous in x, by containment in the nested radius-(r+\(\epsilon\)) compact sets and continuity of capacity along decreasing compact sets (weak compactness of probability measures and lower semicontinuity of Riesz energy prove the latter). By monotonicity of length-normalized capacities in their exponent, (1) precisely implies membership in some \(F_{q,m}\) with rational q and integer m. Conversely such membership gives (1) with that q,m. In a finite collection of these sets, its union has uniform thickness for q the smallest exponent and m the largest integer. Thus finite increasing unions exhaust a set of full \(\mu\)-measure. Restrict \(\mu\) to each such compact union and normalize (ignore the first zero-mass ones). The restricted probabilities converge weakly to \(\mu\) with convergence of \(I_p\), by integrability of its kernel against \(\mu\otimes\mu\). Apply §1 on each and diagonalize in finite replacement radii, obtaining the asserted approximants.

For each *fixed* approximant \(\nu\) with finite \(I_q\) at some q>p, \(I_s(\nu)^{1/s}\longrightarrow I_p(\nu)^{1/p}\) as \(s\downarrow p>0\), by dominated convergence. At \(p=0\), writing \(L(x,y)=\log(1/|x-y|)\), the expansion \(I_s(\nu)=1+s I_0(\nu)+o(s)\) follows by dominating \((e^{sL}-1)/s\le L e^{qL/2}\le C_q e^{qL}\) for \(s\le q/2\); thus the corresponding limit is \(\exp I_0(\nu)\). Test \(V_s(K)\) with each fixed approximant and only then let the approximation error tend to zero. Applied to \(\mu=\mu_p\), this gives \(\liminf_{s\downarrow p} C_s(K)\ge C_p(K)\). The reverse direction is monotonicity, and if \(C_p=0\) the same monotonicity already gives right continuity. If \(C_p>0\), any weak limit of the s-equilibrium probabilities as \(s\downarrow p\) minimizes \(I_p\): use lower semicontinuity and, in the diameter normalization, \(I_p(\mu_s)\le I_s(\mu_s)\) for p>0, or \(I_0(\mu_s)\le s^{-1}\log I_s(\mu_s)\) for p=0. Uniqueness of the p-equilibrium measure, as in Clark–Laugesen's Theorem 1.5, finishes the weak convergence.

## 3. Smooth bodies and thin sets, and the endpoints

If \(\rho\) is a d-Ahlfors regular measure supported on K with d>0, normalize its restriction to \(K\cap\overline B(x,r)\). For \(q<d\), its q-energy is at most a constant times \(r^{-q}\): the mass of a ball of radius t≤r around any support point is at most \(C(t/r)^d\), and integrating this bound by the layer cake for \(a^{-q}\) suffices. This gives common \(q\in(p,d)\) and uniform c in (1). More particularly the same proof works for ambient Lebesgue on K under just a uniform lower density \(|K\cap B(x,r)|\gtrsim r^n\), since the upper bound around other points is automatic. The closure of a bounded Lipschitz domain has this lower bound by the uniform local cone property. A compact C¹ embedded d-manifold, with or without boundary, has the corresponding d-Ahlfors regular volume by finite bi-Lipschitz charts. For a union of a smooth body and finitely many lower-dimensional compact smooth pieces, apply the thickness of one piece through each point; at exponent p any Ahlfors-regular piece of dimension ≤p is null for every finite p-energy measure, so no same-dimensionality assumption is needed for such a finite union.

For d-Ahlfors regular K, \(C_s(K)=0\) for \(s\ge d\): uniform scale-r covers with \(O(r^{-d})\) cells of diameter at most r imply \(\iint {\bf1}_{|x-y|\le r}\,d\nu(x)d\nu(y)\gtrsim r^d\) for any probability \(\nu\), by partitioning into the cover and Cauchy–Schwarz. Layer cake diverges at exponent d, and larger exponents follow. This makes the right-continuity assertion trivial there. The previously known left continuity for every real exponent, including the endpoint d and zero, is Clark–Laugesen Theorem 1.3(ii). At a strictly negative exponent, joint uniform continuity of \((a,s)\mapsto a^{|s|}\) for bounded a and s in a compact negative interval gives continuity of the supremal energy and hence of the negative capacity. This establishes the full continuity statement. In particular the interpretation of smooth boundary as the thin boundary itself also satisfies continuity (when its dimension is positive); a finite zero-dimensional compact set has zero capacity for all nonnegative exponents, so is covered separately by the negative/left-continuity assertions.

## 4. Priority and comparison

Clark–Laugesen Theorem 1.3(iii) proves right continuity if the **equilibrium measure itself** has stronger Riesz energy, and Theorem 1.5(c) uses the same hypothesis for equilibrium-measure continuity. Their examples resolve the smooth-boundary case at the Newtonian exponent, and cite Hardin–Reznikov–Saff–Volberg Corollary 2.9 for a smooth hypersurface in a specified near-dimensional interval. The local replacement argument here does not need that stronger equilibrium regularity at any exponent. They give Carleson's dimension-zero positive logarithmic-capacity example, so there can be no unrestricted right-continuity theorem. Targeted paper searches and catalog searches located no earlier proof of the precise smooth-boundary exponent-continuity conjecture, or of the pointwise local-capacity criterion. The Cinna default-branch item on Fan's interval Riesz capacity concerns maximizing the ratio of two distinct capacities over sets, not continuity in the exponent for a fixed set.
