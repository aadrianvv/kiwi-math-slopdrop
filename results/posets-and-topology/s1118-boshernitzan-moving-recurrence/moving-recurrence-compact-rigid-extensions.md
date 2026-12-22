# Moving multiple recurrence for compact extensions of rigid systems

Research candidate, 17 December 2026. A further, nonalgebraic class for Boshernitzan's 2009 measure moving-recurrence problem. Unlike the algebraic companions, the gap set here is all positive integers, or more generally an IP\(^*\) set. The result allows multiple moving endpoints, arbitrary measurable compact-valued observables and arbitrary starts.

**Theorem.** Let \((Y,\nu,S)\) be a standard probability-preserving ergodic invertible system rigid in measure: there are \(p_j\to+\infty\) with \(U_S^{p_j}\to I\) strongly in \(L^2(\nu)\). Let \(G\) be any compact metrizable group, with Haar probability \(m\), let \(a:Y\to G\) be measurable, and on \(X=Y\times G\) with \(\mu=\nu\times m\) put \(T(y,z)=(Sy,a(y)z)\). For arbitrary \(d\ge1\), starting times \(n_k\in\mathbb Z\), and measurable \(f:X\to M\) with \(M\) a compact metric space,
\[
  \liminf_{k\to\infty}
     \max_{1\le i\le d} d_M(f(T^{n_k}x), f(T^{n_k+ik}x))=0
                       \quad\text{for \(\mu\)-almost every \(x\)} .     \tag{1}
\]
The same holds when gaps \(k\) are restricted to an IP\(^*\) set \(R\), meaning that \(R\) meets the finite-sums set of every infinite positive sequence. In particular it holds for a \(\Delta^*\) set, one meeting the positive difference set of every infinite subset of \(\mathbb N\). This includes measurable factors and compact homogeneous-space quotient extensions, by pulling observables back. The proof does not assume the extension itself rigid or ergodic. It applies, in particular, to every measurable compact-group cocycle over an ergodic compact abelian rotation. The proof for \(d=1\) uses only a second moment, not a deep multiple-recurrence theorem.

## 1. Small ball kernel and the choice of gaps

Equip \(G\) with a compatible bi-invariant metric (for instance maximize an initial compatible metric over left and right common translates). Let \(C\) be a small open ball about the identity, with radius \(r>0\) and \(m(C)=p>0\). For \(g_0=1\) define
\[
  \kappa(g_1,\ldots,g_d)
       =\int_G \prod_{i=0}^d {\bf1}_C(g_i z)\,dm(z).
\]
This is continuous by strong continuity of translations of each indicator in \(L^1(m)\) and telescoping the products. It is invariant under simultaneous conjugation of the \(g_i\), since \(C\) is conjugation invariant; it lies in \([0,p]\) and its support has each \(d_G(g_i,1)\le2r\). Write \(a_k(y)=a(S^{k-1}y)\cdots a(y)\) for \(k>0\), so the analogous cocycle at lag \(ik\) is \(a_{ik}\). If \(F(y,z)=1_C(z)\), then
\[
  c_k:=\int_Y \kappa(a_k(y),a_{2k}(y),\ldots,a_{dk}(y))\,d\nu
       =\int_X \prod_{i=0}^d F(T^{ik}x)\,d\mu .                       \tag{2}
\]

We claim there are \(k_j\in R\) tending to infinity with \(U_S^{k_j}\to I\) strongly and \(c_{k_j}\ge c_*>0\) uniformly.

For \(d=1\) and unrestricted \(R\), use the original rigidity sequence. If \(R\) is \(\Delta^*\), color each pair of distinct rigidity times by whether its positive difference belongs to \(R\). Infinite Ramsey gives an infinite monochromatic subsequence, necessarily the \(R\)-color. Fix \(N\ge2/p\). Choose \(N\) far-apart tail rigidity times \(b_1,\ldots,b_N\), with differences exceeding \(j\) in absolute value and each \(U_S^{b_i}\) within \(1/j\) of identity on the first \(j\) elements of a fixed dense \(L^2\) test family. The square norm of \(N^{-1}\sum_{i=1}^N F\circ T^{b_i}\) is at least \(p^2\) by its integral. The diagonal terms contribute \(p/N\); some off-diagonal correlation is consequently at least \(p^2/2\). Its positive difference \(k_j\) is in \(R\) and \(>j\), with base rigidity on the dense test family by the triangle inequality and unitarity.

For general \(d\) and IP\(^*\) sets \(R\) we use Density Hales–Jewett. Start with a positive increasing subsequence \(b_1,b_2,\ldots\) of rigidity times that satisfies
\[
 \|U_S^{b_i}h_\ell-h_\ell\|_2\le2^{-i}\quad(\ell\le i)
\]
on a fixed countable dense family. Every finite sum of distinct \(b_i\) with indices at least \(j\) is then within \(2^{1-j}\) of identity on the first \(j\) tests, by telescoping powers with their unitary norms. The finite-unions theorem yields an infinite sequence of disjoint successive index blocks with all finite unions having sums in \(R\): color the nonempty finite index sets by whether their sum is in \(R\); the other color would produce an infinite positive sequence whose finite-sums set misses \(R\). Thus replace the \(b_i\)'s by the positive block sums \(b'_i\), retaining tail rigidity on sums by the same telescoping bound. For unrestricted \(R\) no replacement is needed. A \(\Delta^*\) set is IP\(^*\) since the partial sums of any infinite positive sequence have all their positive differences in its finite-sums set.

Now choose a dimension \(N\) for Density Hales–Jewett for alphabet \(\{0,\ldots,d\}\) and density \(p/2\), fixed independent of \(j\). Choose \(N\) such block times \(u_1,\ldots,u_N\) sufficiently far in the tail so every positive finite sum exceeds \(j\) and is rigid on the first \(j\) tests to error \(o(1)\). For each \(x\), record the words \(\omega\in\{0,\ldots,d\}^N\) such that \(F(T^{\sum_i\omega_i u_i}x)=1\). The expected density of marked words is \(p\); the set of \(x\) with density at least \(p/2\) has measure at least \(p/2\). Density Hales–Jewett supplies a combinatorial line on each such fiber. The number of possible lines is finite (depending only on \(N,d\)), so a fixed line works on a set of measure at least \(p/(2\,\#\{\text{lines}\})=:c_*\). Its variable coordinates have positive sum \(k_j\). The fixed coordinates give a common time translation, which disappears by invariance of \(\mu\) in the correlation (2). Therefore \(c_{k_j}\ge c_*\) and \(k_j\in R\), \(k_j>j\). This proves the claim. The selections can be made with \(k_j\) strictly increasing by using the already chosen maximum instead of \(j\).

## 2. Uniformity over arbitrary moving starts

The telescoping cocycle identity is
\[
       a_{ik}(Sy)=a(S^{ik}y)\,a_{ik}(y)\,a(y)^{-1}.
\]
Along the selected \(k_j\), \(U_S^{i k_j}\to I\) strongly for each fixed \(i\le d\). Rigidity implies that \(a(S^{i k_j}y)\) tends in probability to \(a(y)\) for any measurable compact-valued \(a\); approximate \(a\) by a finite measurable partition and apply strong \(L^2\) convergence to its indicators. Thus
\[
  h_j(y)=\kappa(a_{k_j}(y),\ldots,a_{dk_j}(y))
 \quad\text{satisfies}\quad
  \|h_j\circ S-h_j\|_1\longrightarrow0
\]
by uniform continuity, conjugation invariance of \(\kappa\), and its boundedness. The normalized functions \(g_j=h_j/c_{k_j}\) have integral 1 and uniformly bounded sup norms. For every \(u\in L^1(Y)\),
\[
  \sup_{n\in\mathbb Z}\left|\int_Y u(y)g_j(S^n y)\,d\nu-\int_Yu\,d\nu\right|
       \longrightarrow0.                                             \tag{3}
\]
Indeed for a bounded coboundary \(u=v-v\circ S\), the left side is at most \(\|v\|_\infty\|g_j-g_j\circ S\|_1\), uniformly in \(n\). The linear span of bounded coboundaries is norm dense in the mean-zero \(L^1\) functions: its annihilator in \(L^\infty\) consists of the \(S\)-invariant functions and hence constants by ergodicity. Approximation using the uniform sup bound proves (3).

Realize the standard Borel base on a Borel subset of a compact metric probability space, with a compatible ambient metric \(d_Y\); the measurable \(S\) need not be continuous in this realization. Fix a diagonal support width \(\delta>0\) for the product metric on \(X\) and choose \(r\) small so \(2r<\delta\). Let \(L_\delta(x_0,\ldots,x_d)\) be the product of \(\kappa(z_1z_0^{-1},\ldots,z_dz_0^{-1})\) and the indicator that all base coordinates are at \(d_Y\)-distance \(<\delta\) from the first. Its support enforces closeness of all \(d+1\) product endpoints. At \(x_i=T^{n+ik_j}x\), the relative fiber factors equal \(a_{ik_j}(S^n y)\), and the base condition fails with probability \(o(1)\) uniformly in \(n\) by rigidity and invariance. Because both factors of the kernel at the moving endpoints are independent of the initial fiber coordinate, apply (3) to the conditional weight \(u(y)=\int_G w(y,z)\,dm(z)\) to obtain the exact normalized estimate for every joint weight \(w\in L^1(X)\)
\[
 \sup_n\left|
  \int_X w(x)\,\frac{L_\delta(T^n x,T^{n+k_j}x,\ldots,T^{n+dk_j}x)}{c_{k_j}}\,d\mu
                 -\int_X w\,d\mu\right|\to0.                           \tag{4}
\]
The loss from the base condition is uniform for each \(w\): the integrand multiplier is uniformly bounded, and the \(L^1\) integral of \(|w|\) over any set of sufficiently small measure is uniformly small. This explains why measurable rather than continuous cocycles cause no problem.

## 3. Measurable model transfer

If a set \(A\subseteq X\) of positive measure has no sufficiently late moving \(\eta\)-return, choose a compact Lusin set \(D\) on which \(f\) is continuous and with
\(\mu(X\setminus D)<\mu(A)/(2(d+1))\).
Choose \(\delta\) so that product endpoints in \(D\) within this distance have observable distances \(<\eta\). The weighted integral (4) with \(w=1_A\) is \(\mu(A)+o(1)\). An endpoint \(i\) outside \(D\) costs at most \(\mu(X\setminus D)+o(1)\), by changing variables by \(T^{n+ik_j}\) and using (4) with weight \(1_{X\setminus D}\) and starting time \(-ik_j\). The weight here is the indicator of the actual joint base–fiber complement, not a bad set projected to the base: its conditional Haar average has integral exactly \(\mu(X\setminus D)\). Summing over \(0\le i\le d\) leaves a positive integral for arbitrarily late selected gaps, contradiction. Apply to each \(\eta\) and hence obtain (1). When a given gap sequence with values forming a \(\Delta^*\) set is used instead of the increasing ordering, one can take later indices carrying the selected large distinct values.

## 4. Context and prior

Boshernitzan–Glasner [*On two recurrence problems*](https://arxiv.org/abs/0902.3931), Fundamenta Mathematicae **206** (2009), 113–138, Problem 6.1 asks the measure question with \(d=1\), gaps \(k\), and topological models. Their Theorem 6.4 proves a residual conclusion for minimal systems, not (1). Compare Chen–Ma–Wu [*Moving recurrent properties for the doubling map*](https://doi.org/10.3934/dcds.2016.36.2969), Theorem 1.1, for a mixing-on-three-sets result. The general IP\(^*\) and multiple-endpoint argument uses [Furstenberg–Katznelson's Density Hales–Jewett theorem](https://cris.huji.ac.il/en/publications/a-density-version-of-the-hales-jewett-theorem/) and, for restricting to IP\(^*\) gaps, the finite-unions form of [Hindman's theorem](https://doi.org/10.1016/0097-3165(74)90023-5). The pair result for unrestricted gaps has an elementary second-moment proof, and its \(\Delta^*\) version adds only infinite Ramsey. A targeted search did not locate the named moving-recurrence conclusion for these arbitrary measurable compact extensions of rigid bases. Priority is provisional. No claim concerns arbitrary distal systems, all Bohr recurrence gap sets, or general measure-preserving systems.
