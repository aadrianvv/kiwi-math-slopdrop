# The ordinary single-pair leading coefficient, before area conditioning

**Status:** proof on paper; the native Lean modules establish many of the constituent statements, including the actual finite Gaussian soft-wall prefactors. This is not a native verification of the full discrete equivalent, nor a statement that conditioning on one or two integer sizes preserves the coefficient.

Let \(X_i,Y_i\) be independent geometric counts with tail \(\Pr(X_i\ge j)=\exp(-ij/M)\), \(1\le i\le d\), \(M\ge d\). Set
\[
 H(k)=M^{-1}\sum_{i=1}^d\min(k,i)(Y_i-X_i),\quad
 E_g=\{H(k)\ge g(k)\ \text{for all }1\le k\le d\}.
\]
Take \(g=0\) or \(g(k)=k/M\). For any sequence \(d\to\infty\), \(d/M\to\lambda\in[0,1]\), there is a number \(0<c(\lambda)<\infty\), **the same for both choices of \(g\)**, such that
\[
             (d+1)^\theta\,\Pr(E_g)\longrightarrow c(\lambda).
\]
Here \(\theta\) is the same stationary integrated-OU persistence exponent as in the repository's original log-asymptotic. In particular at the typical Durfee ratio \(\lambda=\log 2\) no new exponent or periodic dependence on the last dyadic scale arises. This is an existence proof, not an evaluation of \(c(\lambda)\).

## 1. Construct one coupling for all wall heights

Use the [genuine independent-reserve coupling](R007-INDEPENDENT-MACRO-RESERVE.md): the reference difference sheet \(W\) drives the full soft wall \(A_D\), and the actual two geometric-wing decoders use the rotated inputs \(\sigma_i(S_i\pm(a_iW_i+b_iW'_i))/\sqrt2\), with independent reserve, sum, and auxiliary variables. Here \(\sigma_i=\sigma(i/M)\), \(\sigma(h)=h/(2\sinh(h/2))\), \(\sigma(0)=1\). Choose the orientation so that \(E_0\) corresponds to a nonpositive reference path. On a *whole* packet with maximum index at most \(\sqrt d\), the rotation is identically zero. There choose the permanent marked exponential-wing sampler at artificial heat \(1/L\) and round its realized exponential letters at the actual heats \(i/M\). The deterministic total centered approximation cost of changing from artificial to actual rounded exponentials is bounded: the per-letter rounding errors are \(O(1/L+i/M)\) across at most \(L\) letters, and \(L^2\le M\). Restoring the physical Gaussian cell variance costs at most the previously bounded \(O_p(\sqrt L(1/L+L/M))\). In the singleton packet \(i=1\) take the *positive* wing from a separate independent \(E_1\sim\mathrm{Exp}(1)\) via \(\lfloor ME_1\rfloor\). One may take both singleton wings fresh; all discrepancies there have bounded moments irrespective of \(M\). On the ordinary base law the vector still has exactly the required original product law. No changes are made after conditioning on the wall.

Use \(T=\log(d+1)\), \(\rho(t)=\min(t,T-t)\), \(\eta>0\) sufficiently small, \(Z_T=\Pr(A_0)\), and \(Q_{T,D}=\Pr(\,\cdot\,|A_D)\). The [two-sided physical budget](R007-SHARP-ORDINARY-ORDER.md), which permits the preceding stable singleton, exponential packet and rotation changes, gives:
* for \(w\ge1\) a uniform relative tail \(O_p(w^{-p})\) under \(Q_{T,D}\) for the discrepancy between the two normalized continuous paths bounded by \(w e^{-\eta\rho}\);
* for \(D\ge1\), \(\Pr(E_g\setminus A_D)\le C D^{\alpha-p}Z_T\), \(p>\alpha\);
* \(c Z_T\le \Pr(E_g)\le C Z_T\) uniformly.

For the small deterministic displacement \(g(k)/(2\sqrt k)\), note that \(\sqrt{k}/M\le d^{-1/2}\le C e^{-\eta\rho(\log k)}\) for any sufficiently small fixed \(\eta\). The escape bound for the stricter event also follows simply by inclusion. All of these estimates use the same physical pair and wall, not a new coupling after each \(D\).

## 2. Reduce to the two ends on the rare-event scale

Fix \(D\). For each integer \(j\ge2\) retain only left cuts \(k\le e^j\) and right cuts \(k\ge (d+1)e^{-j}\); denote the two events by \(L_j,R_j\) (using ceilings/floors). On the good discrepancy event, an omitted middle cut which fails forces the actual finite continuous reference within \((D+Cw+C)e^{-\eta\rho(t)}\) of the monitored barrier at its own time \(t=\log k\). The native all-time shell-contact bound sums over shells, *not over integers*. Thus
\[
 0\le Q_{T,D}(L_j\cap R_j)-Q_{T,D}(E_g)
 \le C_p w^{-p}+C_{D,\eta}(1+w)e^{-\eta j}.
\]
First \(w\) can be taken large, and then \(j\) large at that fixed \(w\). It remains to prove existence, independent of the approximating sequence, of \(\lim Q_{T,D}(L_j\cap R_j)\) for fixed \(j\).

## 3. Finite entrance tests, with no atom at zero

Fix \(K=\lfloor e^j\rfloor\). Truncate the entrance arrays after a whole dyadic boundary \(N\ge K\). In every entrance cut the omitted charge is exactly \(k\sum_{i>N}(Y_i-X_i)/M\). Under \(Q_{T,D}\) its largest absolute value has expectation \(\le C K/\sqrt N\): each dyadic count sum has ordinary \(L^2=O(L^{-1/2})\) and the raw packet likelihood domination applies separately before adding the norm bounds. Given every variable other than the one independent \(E_1\), all the retained entrance inequalities impose **one lower threshold** on \(\lfloor ME_1\rfloor/M\). Its conditional price differs uniformly by at most \(1/M\) from \(h\mapsto e^{-\max(0,h)}\), which is 1-Lipschitz. To use this integration also in a joint entrance/exit probability, below we remove the singleton entirely from the exit approximant; the joint approximation incurs the separate exit error, not an assertion of finite conditional independence.

For fixed \(N\), the retained rounded letters use the *same* finite raw white records and ancillary samplers at every sufficiently large \(d\), by Step 1. Normalized \(iX_i/M\) differs from its fixed sampled exponential letter by at most \(i/M\), and \(g(k)\le K/M\). Hence the smoothed entrance price is within \(o(1)\) of a fixed bounded Borel function of the entrance raw recording and independent marks. It is enough to use a countable dense orthonormal family on each log interval to generate all these Borel white records. For the smoothed joint probability the replacement error is \(O(K/\sqrt N)+o(1)\). A bounded factor from an exit test independent of the fresh singleton does not increase this bound.

## 4. A compact, phase-independent exit test

Put \(a=e^{-j}\). For the exit cuts truncate the area contribution from all \(i<\varepsilon(d+1)\), \(0<\varepsilon<a/8\): it is the **same scalar** in every exit cut. Its \(Q_{T,D}\)-expected absolute size after division by \(\sqrt d\) is \(O(\sqrt\varepsilon)+o(1)\). Indeed sum \(O(\sqrt L)\) bounds over the complete early dyadic packets by ordinary \(L^2\) and relative packet pricing; if the cutoff intersects one packet, the same \(O(\sqrt L)\) bound holds for its partial area sum. This removes \(E_1\) from the exit test.

For fixed \(\varepsilon,a\), replace the remaining geometric vectors by the *rotated* thermal Gaussian increments used by their own samplers. Only \(O(1+\log(1/\varepsilon))\) packets meet the support, all of order \(d\) up to constants depending on \(\varepsilon\), so the total relative \(L^1\) error of the normalized supremum tends to zero by the all-prefix power \(1/192\) and Abel summation. A packet cut by the left truncation needs a difference of two prefixes, not a new law. This step does **not** replace \(\sigma(i/M)\) by one. In exit coordinates \(x=k/(d+1)\), after physical rescaling the limiting Gaussian cut is, up to the consistent orientation,
\[
 G_{\lambda,\varepsilon}(x)=\sqrt2\int_{\varepsilon}^1
 \min(1,x/u)\sigma(\lambda u)
 \left(\sqrt{1-u^2}\,dW(u)+u\,dW'(u)\right),\quad a\le x\le1 .
\]
This test is the same fixed Borel function of the right translated raw log cap and fresh reserve noise irrespective of the last dyadic packet's fractional size. Here rescaled physical white increments correspond exactly to translated log-white loads by the isometry. The rescaling \(\sqrt{d+1}/\sqrt d\to1\), the missing terminal unit cell and any partial cutoff cell give \(o(1)\) at fixed \(\varepsilon\).

For precision on this convergence, the deterministic step weights converge in \(L^2[\varepsilon,1]\) by bounded convergence, even at \(u=1\), where the square root need not be Lipschitz. For the readout as a function of \(x\), bound its supremum error by the error at \(a\) plus the integral of the absolute error of its derivative in \(x\). The derivative kernel is \(u^{-1}\mathbf1_{u>x}\) a.e.; the step approximation converges in \(L^2\) at each such \(x\) and is bounded by \(C/\varepsilon\). Ordinary Gaussian moments and dominated convergence establish the \(L^2\) convergence of the supremum. Stochastic Fubini here follows by first checking finite step integrals and then completing in \(L^2\). The same estimate lets the grid mesh tend to zero uniformly in probability. Its transfer to \(Q_{T,D}\) for fixed \(\varepsilon\) uses the *fixed-cap* \(L^2\) domination, tensoring the independent reserve, so does not need conditional independence between Gaussian cells.

Replace the indicator of nonnegative exit minimum by a bounded Lipschitz transition over a window of width \(\delta>0\). The untruncated [independent-reserve strip estimate](R007-INDEPENDENT-MACRO-RESERVE.md) bounds its limiting error by \(C_a\delta\), uniformly in \(d,M\). The scalar \(\sqrt{\varepsilon}\) deletion and the Gaussian approximation then cost \(O(\sqrt{\varepsilon}/\delta)+o(1)\) for this Lipschitz test. The cut subtraction \(0\le g(k)/\sqrt d\le d^{-1/2}\) disappears. At fixed \(j\), choose first a small \(\delta\), then \(\varepsilon\) small relative to \(\delta^2\). There is **no** need to control the fixed-cap likelihood constant as \(\varepsilon\downarrow0\) inside a single bound.

## 5. Take limits in the required order

The actual soft-wall two-cap law (arbitrary supported \(L^2\) log-white observations, bounded Borel end functions and independent auxiliary marks) gives a limit of the product of the fixed approximating entrance and exit tests of Steps 3–4. This is a separated-end **limit**, not independence at finite \(T\). The assertion for bounded tests follows from rectangles by simple functions; integrating out the independent masks at the two ends preserves it. This cap-law ingredient has an explicit source proof in [the raw endpoint reduction](R007-COMPACT-RAW-ENDPOINT-TRANSFER.md); some Lean adapters for the all-Borel version may still be under native replay. The native unmarked soft-wall theorem already gives \((d+1)^\theta\Pr(A_D)\to c_D>0\).

For fixed \(D,j\), send \(d\to\infty\) with \(d/M\to\lambda\), then let the entrance cutoff \(N\) grow and the exit smoothing/truncation errors tend to zero in the specified order. The oscillation of \(Q_{T,D}(L_j\cap R_j)\) is zero. Its value depends only on \(D,j,\lambda\), and is identical for the two choices of \(g\). Now Step 2 gives the limit of \(Q_{T,D}(E_g)\) (or apply its oscillation bound directly). Finally \((d+1)^\theta\Pr(E_g\setminus A_D)=O(D^{\alpha-p})\); send \(D\to\infty\). The upper and lower order bounds make the resulting coefficient finite and strictly positive. All estimates are uniform along any sequence with that limiting \(\lambda\); equivalently, interleave two candidate sequences before applying the same argument. This closes the **pre-area one-pair** prefactor on paper, not the ordered two-partition fixed-area change of measure or the full ranked statement.
