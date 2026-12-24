# Every coset average of a nonnegative positive definite function is continuous

17 December 2026. Research draft, independently proof-checked.

Let \(G\) be a locally compact abelian group, \(H\subseteq G\) a closed subgroup with Haar measure \(dh\), and \(f:G\to[0,\infty)\) continuous and positive definite. Assume only \(\int_H f(h)\,dh<\infty\). Then
\[
 M(x+H)=\int_H f(x+h)\,dh
\]
is finite on every coset and is uniformly continuous, nonnegative and positive definite as a function on \(G/H\). In particular it is bounded by \(M(H)\). The pullback \(x\mapsto f(x+\cdot)\in L^1(H,dh)\) is norm-continuous as a map from \(G\).

This solves [Borisov, *Positive positive-definite functions and measures on locally compact abelian groups* (1999), §5 Question 1](https://arxiv.org/pdf/math/9906126#page=11). In his notation, a *good* \(f\) is continuous nonnegative positive definite; \(f,\widehat f\) are integrable and strictly positive, and their restrictions to all closed subgroups of the respective groups are integrable (Definition 3.1, p. 5). His Theorem 4.1(3), p. 7, gives the identity
\[
 f|^{G/H}(x+H)=M(x+H)/M(H)
\]
with the normalized Fourier-defined corestriction almost everywhere, and asks in Q1 if the equality is instead everywhere. The theorem above gives exactly the affirmative answer on arbitrary LCA groups with no metrizability assumptions, and its basic continuity statement does not need global integrability or any dual hypotheses. A targeted search for the specific question and this pointwise conclusion found no later answer; the tools below are standard elementary positive definiteness and compact approximate invariance.

## Proof

**Subgroup cutoffs.** For each compact \(K\subset H\) and \(\epsilon>0\), there exists a compactly supported continuous positive definite \(\psi:H\to[0,1]\) with \(\psi(0)=1\) and \(\inf_{h\in K}\psi(h)>1-\epsilon\), of the form \(\psi=\rho*\widetilde\rho\) for nonnegative compactly supported \(\rho\in L^2(H)\). Here \(\widetilde\rho(h)=\rho(-h)\).

For an elementary construction, choose a compactly supported continuous nonnegative probability density \(\eta\) on \(H\). Translation continuity in \(L^1(H)\) gives a neighborhood \(U\) of zero with \(\|\eta(\cdot-u)-\eta\|_1<\epsilon\) for \(u\in U\). Cover \(K\) by finitely many \(h_j+U\), \(1\le j\le m\), and convolve \(\eta\) with each of the finitely supported probability measures \(N^{-1}\sum_{k=0}^{N-1}\delta_{k h_j}\), calling the result \(\nu\). Translation by \(h_j\) changes its corresponding discrete factor in total variation norm at most \(2/N\). Other factors are \(L^1\) contractions and commute, so for \(h\in h_j+U\),
\(\|\nu(\cdot-h)-\nu\|_1\le 2/N+\epsilon\). Take \(N\) sufficiently large that this is less than \(2\epsilon\). With \(\rho=\sqrt{\nu}\in L^2\) and \(\|\rho\|_2=1\), we have
\[
 1-\psi(h)=\tfrac12\|\rho(\cdot-h)-\rho\|_2^2
 \le \tfrac12\|\nu(\cdot-h)-\nu\|_1<\epsilon
\]
on \(K\). By Cauchy–Schwarz \(\psi\in[0,1]\) and by the continuity of \(L^2\) translations it is continuous; its autocorrelation form gives positive definiteness and compact support.

**Cutoff limit.** Direct the cutoffs \(\psi_i\) by increasing \(K\) and decreasing \(\epsilon\), so convergence to 1 is uniform on each compact subset of \(H\). Bochner writes \(f(x)=\int_{\widehat G}\chi(x)\,d\mu(\chi)\) for a finite positive measure. The functions
\[
 M_i(x)=\int_H f(x+h)\psi_i(h)\,dh
 =\int_{\widehat G}\chi(x)
       \left|\int_H\rho_i(h)\chi(h)\,dh\right|^2 d\mu(\chi)
\]
are therefore nonnegative and positive definite on \(G\), with
\(M_i(x)\le M_i(0)\le\int_H f\). Fubini here only involves integrable compactly supported cutoffs and a finite measure. For each fixed \(x\), \(M_i(x)\to \int_H f(x+h)\,dh\) even before we know the integral is finite: the limsup is at most the integral by \(0\le\psi_i\le1\), and the liminf is at least the integral over each compact subset of \(H\) by uniform convergence there. Taking the supremum over compact sets gives the full integral by Haar inner regularity for nonnegative continuous functions. Hence the limit is everywhere finite, nonnegative and positive definite on \(G\). It is \(H\)-invariant by Haar translation; thus it is positive definite on \(G/H\) by lifting any finite list of arguments.

**Continuity and identification.** The pullback of \(M\) to \(G\) is lower semicontinuous as a supremum of continuous integrals over compact subsets of \(H\). Hence \(M\) on the quotient is lower semicontinuous and \(M(x+H)\le M(H)\) by positive definiteness. At the identity this implies continuity. The standard positive definite kernel Cauchy–Schwarz inequality gives
\[
 |M(x+H)-M(y+H)|^2\le
 2M(H)\big(M(H)-M(x-y+H)\big),
\]
and therefore uniform continuity. If \(x_i\to x\) as a net in \(G\), pointwise convergence of \(f(x_i+h)\) to \(f(x+h)\) is uniform on compact \(h\)-sets; compact localization then gives
\(\int_H\min(f(x_i+h),f(x+h))\,dh\to M(x+H)\). Indeed the liminf bounds integrals over each compact and the integrand is dominated by the fixed integrable \(f(x+h)\). The \(L^1\) norm continuity follows from the identity “sum of two masses minus twice their overlap.” Under Borisov's hypotheses the normalized Fourier corestriction is continuous and agrees with \(M/M(H)\) almost everywhere by his Theorem 4.1(3); continuous functions differing anywhere differ on an open set whose pullback to \(G\) has positive Haar measure. This gives the required equality at every coset.
