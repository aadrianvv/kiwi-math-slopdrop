# Prescribed essential spectra and a uniform finite-zero gap in Chihara's one-quarter class

Research draft, 18 December 2026. No conclusion is asserted for subclasses with additional monotonicity assumptions.

**Theorem.** For every closed set \(S\subseteq\mathbb R\), possibly empty, there is a determinate monic orthogonal polynomial recurrence
\[
P_n(x)=(x-c_n)P_{n-1}(x)-\lambda_n P_{n-2}(x)
\]
with \(\lambda_{n+1}=n^2\), \(c_n=2n-1+10+\sqrt n+O(n^{3/4})\), and Jacobi essential spectrum exactly \(S\). In every case the \(k\)-th least zero tends to \(-\infty\), and the \(k\)-th largest tends to \(+\infty\), for each fixed \(k\). In particular \(c_n\to+\infty\), \(\lambda_{n+1}/(c_nc_{n+1})\to1/4\), \(\sigma=-\infty,\ \tau=+\infty\) in Chihara's notation, and taking \(S=\mathbb R\) gives the whole real line as the spectrum and as the support of the orthogonality measure.

**Uniform finite-zero gap.** There is a separate example with these same coefficient and extremal-zero properties, \(S=\varnothing\), and not a single zero of any \(P_n\) in \([-2,2]\). Thus when \(\sigma=-\infty\), even with \(\tau=+\infty\), the literal finite-zero density assertion fails in the unrestricted one-quarter class. No claim about density under additional hypotheses is made.

**Problem.** Ted Chihara, §2 of H. S. Cohl, [Report from the Open Problems Session at OPSFA13](https://www.emis.de/journals/SIGMA/2016/071/sigma16-071.pdf#page=2), questions from the 2015 meeting, published 2016; see also [the primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC8474107/). For the one-quarter class with \(\sigma=-\infty\) he asks about an extension of Blumenthal's density theorem and about more examples with spectrum all of \(\mathbb R\). Here the full-line result is about the spectrum of the unique Jacobi operator; the gap result separately treats actual zeros of its finite sections.

## 1. Weighted Laplacian and one-site wells

On finitely supported sequences on \(\mathbb N\) write
\[
 (Ju)_n=(n-1)(u_n-u_{n-1})+n(u_n-u_{n+1})
               +(V_n-v(n))u_n,\qquad V_n=10+\sqrt n .
\tag{1}
\]
The left boundary conductance vanishes at \(n=1\). Changing signs by \((-1)^n\) puts (1) in the conventional Jacobi form: positive off-diagonal \(a_n=n=\sqrt{\lambda_{n+1}}\), diagonal \(c_n=2n-1+V_n-v(n)\). Carleman's criterion \(\sum a_n^{-1}=\infty\) gives essential self-adjointness of (1) and a determinate moment problem. In particular finitely supported sequences are a core; the first coordinate vector is cyclic by three-term recursion, and its spectral measure has support \(\sigma(J)\). The polynomials \(P_n\) are the characteristic polynomials of the principal sections \(J^{[n]}\). Equivalently, their form is (1)'s form with the right boundary term \(n|u_n|^2\) at the last site, not with a Neumann boundary there.

We use centers \(N_j\to\infty\) and pairwise separated intervals
\[
 I_j=[N_j-\lfloor N_j^{3/4}\rfloor,\ N_j+\lfloor N_j^{3/4}\rfloor]\cap\mathbb N,
\]
with at least three intervening sites; \(v(n)\) vanishes except at a center, and \(v(N_j)=v_j\ge0\). All centers can be chosen arbitrarily large. On one \(I=[a,b]\) with center \(N\), let \(H^+\) be the positive operator with form
\[
 \langle H^+u,u\rangle=\sum_{a\le i<b}i|u_{i+1}-u_i|^2+\sum_{a\le i\le b}V_i|u_i|^2.
\]
This has Neumann ends (no boundary bonds). We will also allow \(b\) shortened to \(k\ge N\) with a right Dirichlet end, by adding \(k|u_k|^2\). The left endpoint \(a\) is always unchanged. Let \(H(v)=H^+-v|e_N\rangle\langle e_N|\). Rank-one interlacing says that except for its least eigenvalue, the spectrum of \(H(v)\) is at least \(\min_I V_i\) (or the corresponding interval minimum if shortened).

For \(E<\min_I V_i\), there is exactly one \(v\) giving least eigenvalue \(E\), namely
\[
 v(E)=\frac{1}{\langle e_N,(H^+-E)^{-1}e_N\rangle}
     =\min_{\psi_N=1}\langle (H^+-E)\psi,\psi\rangle .
\tag{2}
\]
Indeed the positive definite form with the coordinate constrained has a unique minimizer, and subtracting its Schur complement at coordinate \(N\) produces a nonnegative form with one-dimensional nullity. The real minimizer may be taken nonnegative by replacing coordinates by their moduli; strict positivity follows from the tridiagonal equations and connectivity. For a full Neumann well, uniformly for \(|E|\le\sqrt N/4\), the tent \(\psi_i=(1-|i-N|/\ell)_+\), \(\ell=\lfloor N^{1/4}\rfloor\), has energy \(O(N/\ell+\sqrt N\,\ell)\) in (2). Thus \(v(E)=O(N^{3/4})\) with an absolute constant.

## 2. A uniform localization estimate

For either well type, suppose its least eigenvalue \(E\le\sqrt N/4\). If its positive ground vector is divided by its value at \(N\), the result satisfies \(\psi_N=1\) and \((H^+-E)\psi=0\) away from \(N\). For all sufficiently large \(N\),
\[
 0\le \psi_i\le 2e^{-\eta|i-N|},\qquad
 \|\psi\|_2^2\le C N^{1/4},\qquad
 \eta=cN^{-1/4}
\tag{3}
\]
for fixed absolute \(c>0\) sufficiently small. To see this, \(i\asymp N\) on the interval, and each exponential \(e^{\pm\eta i}\) is a positive supersolution of the interior equation: the operator divided by the exponential is
\[
 V_i-E+(i-1)(1-e^{\mp\eta})+i(1-e^{\pm\eta})
 \ge V_i-E-O(N\eta^2+\eta)>0.
\]
On the right with a Neumann end at \(b\), compare with \(e^{-\eta(i-N)}+e^{-\eta(2b+1-i-N)}\), whose value at \(b+1\) equals that at \(b\); on the left use \(e^{-\eta(N-i)}+e^{-\eta(N+i-2a+1)}\), whose value at \(a-1\) equals that at \(a\). Each reflected term is no larger than the first term on its side. On a Dirichlet right use just the decaying exponential with positive exterior value, dominating the zero ghost value. These barriers are at least 1 at \(N\), and \(V_i-E>0\) gives the discrete maximum principle on each side (a positive maximum of the difference would contradict its equation). Summing the geometric square bound proves (3). There is no lower bound assumption on \(E\) here.

A unit ground vector \(\phi\) has center value at most 1, so (3) also bounds its endpoints. Extend it by zero across actual interval boundaries. Its residual \((J-E)\phi\), or \((J^{[n]}-E)\phi\) when it is a well in a principal section, has norm at most
\[
 \epsilon(N)=C N e^{-c_1\sqrt N}.
\tag{4}
\]
Indeed changes from restoring omitted bonds are supported on the two endpoints of each restored bond and have size at most the bond conductance times the ground-vector endpoint value. A full Neumann well has both endpoints at distance \(\lfloor N^{3/4}\rfloor\) from \(N\). For a naturally truncated terminal well the right end is already Dirichlet as in the principal section, hence no residual on that side, even when \(k=N\). The left distance is unchanged.

## 3. Arbitrary closed essential spectrum

Choose a sequence of real numbers \(E_j\) with precisely \(S\) as its set of finite accumulation values of subsequences with indices tending to infinity, and also having a subsequence tending to \(-\infty\). For example, if \(S\ne\varnothing\), interleave \(-j\) with a sequence in \(S\) repeating every term of a countable dense subset infinitely often; if \(S=\varnothing\) take just \(-j\). Choose separated centers so large that \(|E_j|\le\sqrt{N_j}/4\) and \(\sum_j\epsilon(N_j)<1/10\). In the full Neumann well tune \(v_j\) by (2) and let \(\phi_j\) be its unit ground vector, extended by zero. We have \(v_j=O(N_j^{3/4})\); (1) therefore gives the claimed coefficient estimate and ratio.

Here is the exact operator gluing, to control absence as well as presence of essential spectrum. Set \(W=\overline{\mathrm{span}}\{\phi_j\}\) and let \(P\) denote its orthogonal projection. Nonadjacent supports imply \(\langle\phi_i,J\phi_j\rangle=0\) for \(i\ne j\). Write \(E_j'=\langle\phi_j,J\phi_j\rangle=E_j+O(\epsilon(N_j))\). The operator
\[
 K=\sum_j |(I-P)(J-E_j)\phi_j\rangle\langle\phi_j|
\]
converges in trace norm by (4). The self-adjoint bounded perturbation \(J_0=J-K-K^*\) has \(J_0\phi_j=E_j'\phi_j\). Thus \(W\) and \(W^\perp\) reduce \(J_0\), and \(J_0|_W\) is the real diagonal operator with eigenvalues \(E_j'\). Its essential spectrum is exactly \(S\), since the shifts tend to zero.

The complementary restriction has compact resolvent. The projection \(I-P\) carries finitely supported sequences to finitely supported sequences, since each such support meets finitely many wells, so its image of the core is a core for the reducing restriction. On this core, remove the nonnegative bond squares crossing between wells and gaps. The vector in each well is orthogonal to that well's ground state, so the second-eigenvalue lower bound gives energy at least its norm squared times \(\min_{i\in I_j}V_i\). In the gaps the pointwise potentials \(V_i\) bound below. Also \(K+K^*\) has zero quadratic form on \(W^\perp\). We conclude
\[
 \langle J_0u,u\rangle\ge\sum_i w_i|u_i|^2,\qquad w_i\longrightarrow+\infty .
\]
This extends to the operator domain by core approximation and Fatou. The resolvent maps the unit ball to a set with a bounded right-hand side, hence uniformly small tails and compact closure in \(\ell^2\). By invariance under compact self-adjoint bounded perturbation, \(\sigma_{\rm ess}(J)=\sigma_{\rm ess}(J_0)=S\).

For any fixed \(k\) and negative threshold choose \(k\) of the separated wells with \(E_j'\) below that threshold. Their span is an admissible Rayleigh test space once a principal section contains their supports; the off-diagonal pairings vanish, so min-max forces its \(k\)-th least eigenvalue below the threshold. For the opposite end, choose \(k\) pairwise nonadjacent coordinates with \(c_i\) above any desired positive threshold. This proves both extremal-zero assertions, not just the unboundedness of operator spectrum.

## 4. A single gap in every principal section

Take a fresh sequence of widely separated centers as before. Fix a sufficiently large absolute \(C_0\) and select \(v\) at center \(N\) in the interval
\[
 [C_0 N^{3/4},(C_0+1)N^{3/4}].
\tag{5}
\]
On a full Neumann well, or one with a Dirichlet cut at \(k\ge N+\ell\), the tent of §1, zero at a cut endpoint when necessarily \(k=N+\ell\), gives lowest eigenvalue at most \(-c_2\sqrt N\): its positive energy is at most a fixed multiple of \(N^{3/4}\), the negative term is \(-v\), and norm squared is \(O(\ell)\). Choose \(N\) large enough that this is \(<-10\). If \(k<N\), there is no defect and the partial well is positive.

For each remaining terminal cut \(N\le k<N+\ell\), use (2) on the mixed-end interval \([a,k]\), denoting the resulting tuning function by \(v_k(E)\). In \(-4\le E\le4\) the constrained minimizer is analytic (positive definite inversion). Differentiating its energy, the terms from the derivative of the minimizer vanish by stationarity and its fixed center value. Thus \(v_k'(E)=-\|\psi_E\|^2\), bounded in magnitude by \(C N^{1/4}\) by (3). The set of defect values giving a least eigenvalue in \([-4,4]\) is exactly \(v_k([-4,4])\). The union over the \(\ell\) cuts has total length \(O(N^{1/2})\), smaller than the length \(N^{3/4}\) of (5) for large \(N\). Choose \(v\) outside the union. Consequently every terminal cut, and the full Neumann well, has no eigenvalue in \([-4,4]\). All except a possible negative ground remain at least 4. The full Neumann energies go to \(-\infty\) as \(N\to\infty\).

Now fix any \(n\). Split \(J^{[n]}\) into its complete wells, its possible terminal partial well, and the gaps by removing the interblock bond squares; do not remove the physical right boundary term. If \(n\) equals the last site of a well, treat that well as mixed-end, so the term belongs to it. A partial well before its center has no defect. Let \(W_n\) span the extended unit negative ground states of all wells in this decomposition. Those of a terminal well have just the left gluing residual, and all residuals satisfy (4). As before their disjoint spacing yields zero off-diagonal matrix elements within \(W_n\). Subtract the self-adjoint off-diagonal correction \(K_n+K_n^*\) defined as in §3. Its norm is at most \(2\sum_j\epsilon(N_j)<1\). The resulting operator reduces \(W_n\) with eigenvalues \(<-3\), and the complementary form is at least 4 by discarding the nonnegative crossing bonds and using the well bounds. A self-adjoint finite-dimensional norm perturbation \(<1\) cannot move any of these eigenvalues into \([-2,2]\). This works also if \(W_n=0\) or there is no well.

The spectral argument of §3 works for the full Neumann wells of this example because it uses (3)–(4), valid at arbitrarily negative energies, and the second-eigenvalue bound. Their ground energies tend to \(-\infty\), so its essential spectrum is empty. The same min-max tests give the claim about both extremal-zero limits.

## 5. Scope and priority

Chihara's earlier [The one-quarter class of orthogonal polynomials](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-21/issue-1/The-one-quarter-class-of-orthogonal-polynomials/10.1216/rmjm/1181072999.pdf#page=9) treats both critical and more regular cases. Its Theorem 4.3 allows two-sided discrete spectra under different hypotheses: \(c_n\) may take both signs and the absolute coefficient ratio has limsup strictly below \(1/4\). This does not give the critical positive growing diagonal here. Results on regular modulated Jacobi coefficients do not address the unrestricted sparse defects in (1). A targeted search of the exact Chihara question, sparse unbounded Jacobi essential spectra, and the public Kiwi and Solved Conjectures indexes found no matching theorem. This is a targeted screen, not an exhaustive priority claim.

**Further scope.** [Świderski’s 2016 result, §5.2](https://link.springer.com/article/10.1007/s00365-015-9308-0#Sec15) concerns a finite lower endpoint under additional regularity assumptions. Meixner–Pollaczek is mentioned in the original problem as a full-line example; standard fixed-parameter coefficients with a positive diverging diagonal have a limiting ratio above one quarter, as follows from [DLMF 18.22.8](https://dlmf.nist.gov/18.22.E8).
