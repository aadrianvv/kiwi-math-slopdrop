# Canonical similarity for inner-generated Bergman invariant subspaces

Let \(0<p<\infty\), \(\alpha>-1\), and \(A_\alpha^p=A^p(\mathbb D,(1-|z|^2)^\alpha dA)\). For a classical inner function \(\Theta\), write \(I_\Theta\) for the closure of its polynomial multiples in \(A_\alpha^p\). For \(p<1\), “similarity” means a bounded invertible complex-linear intertwiner of the corresponding quasi-Banach spaces.

Write an inner function as \(B S_\mu\), where \(B\) is a Blaschke product, \(S_\mu\) the singular inner function of a finite positive singular measure on \(\mathbb T\). Use the **reduced inner generator** \(B S_{\mu_C}\), where \(\mu_C\) is the part of \(\mu\) carried on a countable union of null Beurling–Carleson sets. The complementary Korenblum–Roberts singular factor is cyclic and can be dropped without changing the subspace.

**Theorem 1.** For two reduced inner generators \(\Theta_1,\Theta_2\), the following are equivalent:
1. \(M_z|_{I_{\Theta_1}}\) and \(M_z|_{I_{\Theta_2}}\) are similar.
2. The canonical multiplier \(f\mapsto (\Theta_2/\Theta_1)f\), with the quotient continued across the zeros of \(\Theta_1\) when applied to \(f\in I_{\Theta_1}\), is a bounded isomorphism from \(I_{\Theta_1}\) onto \(I_{\Theta_2}\).
3. The two explicit weighted norms on polynomials satisfy
\[
       \|\Theta_1 P\|_{A_\alpha^p}\asymp\|\Theta_2 P\|_{A_\alpha^p}
       \quad\text{uniformly over polynomials }P .
       \tag{1}
\]
Moreover, every similarity has the form in item 2 followed by multiplication by a bounded analytic function with bounded analytic inverse. At \(p=2\), (1) is the uniform two-sided Loewner comparison of the finite moment matrices of \(|\Theta_j|^2(1-|z|^2)^\alpha dA\).

**Theorem 2.** If \(\mu,\nu\) are finite sums of positive point masses (allowing the empty sum), then \(M_z|_{I_{S_\mu}}\) and \(M_z|_{I_{S_\nu}}\) are similar if and only if their sets of atoms are identical. The values of the positive atom masses do not matter. This is a function-theoretic classification rather than only a test for similarity.

**Source and scope.** Zhu’s question asks when two invariant Bergman restrictions of \(M_z\) are similar, and is restated explicitly in the introduction of [Ji–Ji–Keshari–Xu, *On the similarity of operators restricted to an invariant subspace*, 2025](https://doi.org/10.1016/j.bulsci.2025.103712), where the authors describe the case of singular inner generators with one common atom and different positive masses as prior. The common-single-atom case is also stated in [*Theory of Bergman Spaces*, 2000, Chapter 6 exercise 12, printed p. 188](https://ebooks.karbust.me/Mathematics/Haakan%20Hedenmalm%2C%20Boris%20Korenblum%2C%20Kehe%20Zhu%20-%20Theory%20of%20Bergman%20Spaces%20%282000%29%20%5B978-1-4612-0497-8%5D.pdf#page=198). Korenblum–Zhu’s [2005 complementability paper](https://doi.org/10.1112/S0024610704006180) treats the single-atom class. Aleman–Richter–Sundberg [*The majorization function and the index of invariant subspaces in the Bergman spaces*, Lemma 6.2(a)](https://web.math.utk.edu/~srichter/papers/ind1.pdf#page=29) already gives an exact stronger formula for the one-atom evaluation norm in unweighted \(A^p\); it uses a result of Duren–Khavinson–Shapiro–Sundberg. [Ji et al.'s preprint, Theorems 1.3 and 1.4](https://arxiv.org/pdf/2012.13535#page=2) also credits Bourdon's whole-ambient similarity criterion for Blaschke products with zeros forming a finite union of interpolating sequences in the unweighted Hilbert case. We do not claim the common-single-atom similarity or the unweighted evaluation formula as new. The new claims are the canonical comparison theorem for arbitrary reduced inner generators and the finite-support classification. General invariant subspaces need not have classical inner generators; no assertion is made about those.

## 1. Divisibility and the reduced modules

Use normalized arc measure \(dm\), the usual Poisson kernel \(P_\xi(z)=(1-|z|^2)/|\xi-z|^2\), and \(\mathcal P\mu(z)=\int P_\xi(z)d\mu(\xi)\), so \(|S_\mu|=e^{-\mathcal P\mu}\). For a null closed Beurling–Carleson set with complementary arcs \(J_k\), the defining entropy condition is \(\sum_k |J_k|\log(1/|J_k|)<\infty\) in normalized arc lengths. We use two established facts:

* The Korenblum–Roberts theorem gives cyclicity of \(S_{\mu-\mu_C}\) in \(A_\alpha^p\). A convenient explicit all-\(p\) reference is Limani–Malman, [*Inner functions, invariant subspaces and cyclicity in \(P^t(\mu)\)-spaces*, §1 and Theorem 1.3](https://malman.eu/website/pdfs/ptmuinner.pdf#page=7), taking the boundary measure zero and the interior measure \((1-|z|^2)^\alpha dA\), comparable to their standard weight. Multiplying polynomial approximations of 1 by \(B S_{\mu_C}\) and using the bounded analytic multiplier property proves \(I_{B S_\mu}=I_{B S_{\mu_C}}\).
* For reduced \(\Theta\), one has the **permanence of the inner factor**: if \(g\in I_\Theta\cap H^\infty\), then \(g/\Theta\in H^\infty\). For \(p\ge1\), this follows from [Limani–Malman, Proposition 4.1](https://malman.eu/website/pdfs/ptmuinner.pdf#page=13), whose stronger Smirnov assertion applies here. For \(0<p<1\), embed \(A_\alpha^p\) continuously into \(A_\beta^1\) with \(\beta=\alpha+(\alpha+2)(1-p)/p\). Indeed the disc submean estimate gives
\[
 |f(z)|^p\le C\|f\|_{A_\alpha^p}^{p}(1-|z|^2)^{-\alpha-2},
\]
and bounding \(|f|^{1-p}\) by this estimate in the \(A_\beta^1\) integral proves the embedding. This transfers permanence under polynomial approximation to \(A_\alpha^p\). In every case the Smirnov quotient has bounded boundary modulus \(|g|\) almost everywhere because \(|\Theta|=1\) there, and hence is bounded by the Smirnov maximum principle.

Here bounded analytic functions act boundedly on any of the subspaces \(I_\Theta\): approximate a bounded multiplier \(h\) by its radial dilates, which can each be approximated uniformly on the closed disk by polynomials, and use dominated convergence on \(|g|^p\) for fixed \(g\in I_\Theta\). The same argument applies to \(A_\alpha^p\); also polynomials are dense in \(A_\alpha^p\) by radial dilation and uniform approximation. The dilation convergence in norm follows, for example, by monotonicity of circular \(p\)-means of analytic functions and splitting at a circle close to the boundary.

For a classical inner generator \(\Theta\) define
\[
 X_\Theta=\{f\in\operatorname{Hol}(\mathbb D):\ \Theta f\in I_\Theta\},
 \qquad \|f\|_{X_\Theta}=\|\Theta f\|_{A_\alpha^p}.
\]
The multiplication by \(\Theta\) is an isomorphism onto \(I_\Theta\), since compact convergence of its polynomial multiples enforces all zeros of \(\Theta\), with multiplicities. The polynomials are dense in \(X_\Theta\). Its norm convergence implies locally uniform convergence after division by \(\Theta\): use the \(A_\alpha^p\) evaluation estimate on compact sets away from zeros, and at each of the finitely many zeros on a compact subdisk use the maximum principle on a small enclosing circle. These facts also show that every bounded analytic function acts boundedly on \(X_\Theta\).

## 2. Any similarity is canonical up to invertible bounded multiplication

A bounded intertwiner \(T:X_{\Theta_1}\to X_{\Theta_2}\) satisfies \(TP=P(T1)\) for polynomials and is therefore multiplication by the holomorphic function \(H=T1\), by density and compact convergence. If \(T\) is invertible its inverse is also an intertwiner, hence a multiplier with multiplier function \(1/H\); in particular \(H\) is zero-free. Denote the point-evaluation norms of the reduced and ambient spaces by \(d_j(z)=\|\mathrm{ev}_z\|_{X_{\Theta_j}}\) and \(d_0(z)=\|\mathrm{ev}_z\|_{A_\alpha^p}\). For \(z\) not a zero of \(\Theta_j\),
\[
          d_0(z)\le d_j(z)\le d_0(z)/|\Theta_j(z)|.
\]
The first inequality uses the norm bound \(\|\Theta_j P\|_{A_\alpha^p}\le\|P\|_{A_\alpha^p}\) on dense polynomials; the second follows by evaluating \(\Theta_j f\). Boundedness of \(T,T^{-1}\) gives \(|H(z)|d_1(z)\asymp d_2(z)\). Writing \(\Theta_1=B_1S_\mu,\ \Theta_2=B_2 S_\nu\), where the singular measures are already reduced, we get the one-sided bounds
\[
 -C-\mathcal P\mu(z)+\log|B_1(z)|\ \le\ \log|H(z)|\
          \le C+\mathcal P\nu(z)-\log|B_2(z)|.
 \tag{2}
\]

Let \(U=\log|H|\), harmonic on the disk. Jensen's formula for any Blaschke product gives \(\int_{\mathbb T} -\log|B_j(r\xi)|dm(\xi)\to0\) as \(r\uparrow1\), including zeros at 0 by adding their \(\log r\) terms. Thus \(U(r\xi)\,dm(\xi)\) has uniformly bounded total variation for \(r\) near 1. A weak limit \(\sigma\) along a subsequence represents \(U=\mathcal P\sigma\), by the Poisson formula on the circles of radius \(r\). The Poisson kernels centered at \(z/r\) converge uniformly for fixed \(z\), so weak convergence suffices. Applying (2) to nonnegative continuous boundary test functions, the Blaschke terms tend to zero in \(L^1(dm)\), while Poisson smoothing of \(\mu,\nu\) tends weakly to those measures. Consequently
\[
             -C\,dm-\mu\ \le\ \sigma\ \le\ C\,dm+\nu .
\]
Writing \(\sigma=b\,dm+\kappa_+-\kappa_-\), with singular Jordan parts mutually singular, we have \(|b|\le C\), \(\kappa_+\le\nu\) and \(\kappa_-\le\mu\). Exponentiating the Herglotz transform gives, up to phase,
\[
          H=H_0\,S_{\kappa_-}/S_{\kappa_+},\qquad
          H_0,\;1/H_0\in H^\infty .
\]
This uses only the harmonic representation and zero-freeness of \(H\).

Because \(H=T1\in X_{\Theta_2}\), the function
\[
            \Theta_2 H=B_2 H_0 S_{\nu-\kappa_++\kappa_-}
\]
belongs to \(I_{\Theta_2}\) and is bounded analytic. Permanence in §1 gives \(H\in H^\infty\). Applying the same argument to
\(\Theta_1/H = B_1 H_0^{-1}S_{\mu-\kappa_-+\kappa_+}\) gives \(1/H\in H^\infty\). Thus \(T\) followed by multiplication by \(1/H\) on \(X_{\Theta_2}\) is the identity identification \(X_{\Theta_1}\to X_{\Theta_2}\) and is a bounded isomorphism. This proves items 2 and 3. Conversely (1) gives the identity isomorphism by completion and therefore gives item 2, which itself intertwines \(M_z\). Returning to the unreduced modules proves the stated form of every similarity with respect to their reduced inner generators.

## 3. One atom: norm comparison and evaluation estimate

Use the Cayley coordinate \(w=(\xi+z)/(\xi-z)\) for \(\xi\in\mathbb T\), with inverse \(\phi\). Let \(w=x+iy\), so \(x=P_\xi(z)>0\). For an atom of mass \(s>0\) the inner factor becomes \(e^{-sw}\). In the half-plane \(\mathbb H=\{\Re w>0\}\), the conformal unitary (isometry for all \(p\)) uses the factor \(2^{\alpha/p}\phi'(w)^{(\alpha+2)/p}\) with any analytic choice of the power: \(1-|\phi(w)|^2=2x|\phi'(w)|\). Thus the reduced norm is the completion of the analytic \(A^p(\mathbb H,x^\alpha dA)\) functions \(g\) in the norm
\[
  N_s(g)^p=\int_0^\infty e^{-p s x} x^\alpha M_g(x)\,dx,\qquad
  M_g(x)=\int_{\mathbb R}|g(x+iy)|^p\,dy .
  \tag{3}
\]
Indeed under the isometry the closure of \(\Theta A_\alpha^p\) is the closure of \(e^{-sw}A^p(\mathbb H,x^\alpha dA)\). The closure of the polynomial multiples equals that of \(\Theta A_\alpha^p\) by bounded multiplication and density.

On the unexponentially weighted half-plane space, \(M_g\) is nonincreasing. For detail, submean on radius-\(x/4\) discs and integration in \(y\) gives
\[
  M_g(x)\le C x^{-1}\int_{3x/4}^{5x/4}M_g(u)\,du
       \le C_\alpha x^{-\alpha-1}\|g\|_{A^p(\mathbb H,x^\alpha dA)}^p .
\]
In particular \(M_g(x)\to0\) as \(x\to\infty\). It is continuous: for \(x\) in a short compact interval about \(x_0>0\), the submean estimate is bounded above by a fixed constant times the integral of \(|g(u+iv)|^p\) over \(u\) in a fixed compact interval about \(x_0\), \(|v-y|\le x_0/2\), which is integrable in \(y\). Subharmonicity of \(|g|^p\) integrated against \(\psi(x)\eta(y/R)\), where \(\psi\ge0\) is smooth compactly supported and \(0\le\eta\le1\) is a smooth cutoff equal to 1 near 0, and passage to \(R\to\infty\), yields \(M_g''\ge0\) in distributions. The cutoff second derivative contributes \(O(R^{-2})\) by the local \(x\)-integrability of \(M_g\). A nonnegative convex function tending to zero at infinity is nonincreasing.

Hence for \(t\ge s>0\), change variables \(x=(t/s)u\) in (3) and apply monotonicity to get
\[
                 N_t(g)^p\le N_s(g)^p\le (t/s)^{\alpha+1} N_t(g)^p .
                 \tag{4}
\]
This proves the one-atom comparison of norms directly for any \(\alpha>-1,\ p>0\).

At \(w_0=x+iy\), write \(D_s(w_0)\) for the evaluation norm in (3). A disc submean estimate and \(M_g\)'s monotonicity give \(|g(w_0)|^p\le C M_g(x/2)/x\). On the other hand
\[
 N_s(g)^p\ \ge\
 M_g(x/2)\int_0^{x/2} e^{-p s u}u^\alpha du
 \ \asymp\ M_g(x/2)\min(x,s^{-1})^{\alpha+1}.
\]
The lower bound on \(D_s\) comes from \(g(w)=(w+x-iy)^{-\gamma}\), with \(\gamma p>\alpha+2\). It is in the unexponentially weighted space, has \(p\)-power value \((2x)^{-\gamma p}\), and
\[
 M_g(u)=C_{\gamma,p}(u+x)^{1-\gamma p},\qquad
 N_s(g)^p\le C x^{1-\gamma p}\min(x,s^{-1})^{\alpha+1}.
\]
For the latter estimate, first discard the exponential and substitute \(u=xv\), then alternatively bound \((u+x)^{1-\gamma p}\le x^{1-\gamma p}\) and integrate the exponential. These bounds include \(s=0\) with \(s^{-1}=\infty\). Altogether
\[
               D_s(w_0)^p\asymp x^{-1}\min(x,s^{-1})^{-\alpha-1}.
\]
Taking the ratio to \(s=0\), the conformal factors cancel. On the disk the ratio of the one-atom reduced evaluation norm to the ambient one therefore satisfies
\[
 \left(\frac{d_{S_{s\delta_\xi}}(z)}{d_0(z)}\right)^p
                  \asymp 1+(sP_\xi(z))^{\alpha+1}.
                  \tag{5}
\]
All estimates initially on the dense half-plane space extend by completion. When \(\alpha=0\), the exact formula already known from Aleman–Richter–Sundberg's Lemma 6.2(a) is \(1+ps P_\xi(z)\) in (5).

## 4. Finitely many atoms

If the two positive measures have the same finite atomic support \(\{\xi_1,\ldots,\xi_m\}\), choose small disjoint fixed neighborhoods \(U_j\) of the \(\xi_j\) in the closed disk. All factors associated with other atoms are bounded below on \(U_j\); all factors are bounded below off the union. Write \(\mu_j,\nu_j\) for the restrictions to \(\{\xi_j\}\). For a polynomial \(P\), on \(U_j\) the \(L^p\) norm of \(S_\nu P\) is bounded by that of \(S_{\nu_j} P\), and this in turn is bounded by a fixed multiple of the full \(A_\alpha^p\) norm of \(S_{\nu_j} S_{\mu-\mu_j}P\). Apply the one-atom comparison (4) to \(S_{\mu-\mu_j} P\) to bound it by a fixed multiple of \(\|S_\mu P\|_{A_\alpha^p}\). On the complement the same estimate follows from \(|S_\mu|\) being bounded below there. Summing the \(p\)-th powers on the finitely many sets, and reversing the sides, proves (1).

If an atom \(\xi\) of mass \(s\) occurs in \(\mu\) but not \(\nu\), then \(d_{S_\mu}(z)\ge d_{S_{s\delta_\xi}}(z)\), by \(|S_\mu|\le |S_{s\delta_\xi}|\) and testing polynomials. Near \(\xi\), finiteness of the other support gives \(|S_\nu(z)|\ge c>0\), whence \(d_{S_\nu}(z)\le c^{-1}d_0(z)\). Formula (5) makes the ratio \(d_{S_\mu}(z)/d_{S_\nu}(z)\) unbounded on the radius to \(\xi\). This contradicts (1), which is necessary by Theorem 1. Reverse the roles if necessary. This proves Theorem 2 including the zero-measure cases.
