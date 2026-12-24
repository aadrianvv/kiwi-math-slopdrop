# Delay-invariant \(H_2\) realization with a Banach input, and a Hilbert–Hilbert obstruction

Use causal functions extended by zero to negative times, and write \(S_a f(t)=f(t-a)\) for the causal delay of length \(a\ge0\). For an \(r\)-by-\(m\) causal kernel the \(H_2\) norm means \(\|H\|_{\mathcal H_2}^2=\int_0^\infty\|H(t)\|_{\mathrm{HS}}^2\,dt\), and \(T_Hw=H*w\) has zero initial state.

**Theorem.** There are fixed spaces of actual deterministic causal signals, a Banach input space \(\mathcal D\) and a Hilbert output space \(\mathcal E\), with every \(S_a\) isometric on both, such that \(\|T_H:\mathcal D\to\mathcal E\|=\|H\|_{\mathcal H_2}\) for every square-integrable causal kernel. Inputs are bounded smooth functions and outputs are smooth locally. On the other hand, with **both** spaces Hilbert and even one common positive delay \(S_a\) acting isometrically, there is no uniform upper bound \(\|T_H\|\le C\|H\|_{\mathcal H_2}\) for all \(H\) if one nonzero convolution kernel below has nonzero operator; in particular there is no finite two-sided distortion. This obstruction already holds for real scalar stable strictly proper rational systems whenever \(\mathcal D\subset L^1_{\rm loc}\) and \(\mathcal E\) embeds continuously into distributions on \((0,\infty)\). For all causal \(L^2\) kernels the obstruction needs no such convergence condition on the spaces, only that the stated convolutions are defined as actual signal operators.

This is a companion to the [sparse-pulse Hilbert realization](bernstein-h2-induced-sparse-causal-pulses.md) for [Bernstein's 1992 question, §4, p. 417](https://websites.umich.edu/~dsbaero/library/BernsteinOpenProblems.pdf#page=9). That result gives two Hilbert spaces but its input is not invariant under arbitrary delays. The time invariance established here is precisely norm-preserving right translation of causal signals, not a pointwise space-time norm of the separable type. The negative assertion is distinct from the spatial Frobenius obstruction of [Chellaboina–Haddad](https://haddad.gatech.edu/journal/00478340.pdf), and applies even with one input and one output. The usual \(L^1\to L^2\) scalar realization is consistent: only the second space is Hilbert.

## 1. Exact realization with delay isometries

Fix \(0\le p\in C_c^\infty(0,1)\), nonzero, pulse locations \(t_k=4^k\) for \(k\ge1\), and cycle the colors \(j_k\) through \(1,\ldots,m\). Put
\[
 w_0(t)=\sum_{k\ge1} p(t-t_k)e_{j_k}.
\]
Let \(\mathcal M_+\) denote the Banach space of finite signed Borel measures supported on the causal half-line, with total variation norm (the \(+\) refers to the support half-line, not measure positivity). Define the input functions and their norm by
\[
 w_\nu=w_0*\nu,\qquad \|w_\nu\|_{\mathcal D}=\|\nu\|_{\rm TV}
 \quad(\nu\in\mathcal M_+).
\]
These are bounded smooth ordinary functions: each derivative of the zero-extended \(w_0\) is globally bounded (the pulses are disjoint), and differentiation through the finite measure is legitimate. Laplace transforms for real \(\sigma>0\) satisfy \(\widehat w_\nu(\sigma)=\widehat w_0(\sigma)\widehat\nu(\sigma)\) by absolute Fubini since \(w_0\) is bounded and \(\nu\) finite. Each component of \(\widehat w_0(\sigma)\) is strictly positive, so \(w_\nu=0\) implies \(\nu=0\) by uniqueness for Laplace transforms of finite measures. Thus this is an actual Banach signal space; measures are only coordinates for its functions. Causal delay replaces \(\nu\) by \(\delta_a*\nu\), preserving total variation and the norm.

For \(h=(h_1,\ldots,h_m)\) with \(h_j\in L^2(\mathbb R_+;\mathbb R^r)\), put
\[
 \mathcal J h(t)=\sum_{k\ge1}(p*h_{j_k})(t-t_k).
\]
This is smooth locally since every window sees only finitely many terms and convolution of an \(L^2\) kernel against a smooth compactly supported \(p\) is smooth. The map is injective by the following short recovery argument. Fix a finite window length \(L\). At time \(t_k+u\) for \(0\le u\le L\) and large \(k\), the current pulse response is \((p*h_{j_k})(u)\); the other responses have lag in \(I_k=[t_k-t_{k-1}-1,t_k+L]\). At fixed \(u\) their smaller lag intervals are disjoint, so the uniform absolute error is at most \(\|p\|_2\sqrt{k e_k}\) with \(e_k=\sum_j\int_{I_k}|h_j|^2\). For large \(k\), the \(I_k\)'s are disjoint and \(\sum e_k<\infty\). On each color take \(1/k\)-weighted averages of the observed windows. Their denominator diverges, and the normalized error tends to zero by Cauchy–Schwarz, so they recover \(p*h_j\) uniformly on every finite window. The strictly positive Laplace transform of \(p\) then recovers \(h_j\).

The output space \(\mathcal E=\mathcal J((L^2)^m)\) with norm \(\|\mathcal J h\|_{\mathcal E}^2=\sum_j\|h_j\|_2^2\) is therefore a Hilbert space of functions. Delaying the output by \(a\) replaces each decoded \(h_j\) by its causal delay \(S_a h_j\), of the same \(L^2\) norm. To identify the convolution on \(w_\nu\), associativity is justified on every finite horizon \([0,T]\): \(H\in L^2\) is \(L^1\) there, \(w_0\) is bounded, \(\nu\) has finite variation, and the absolute double integral is bounded by \(\|w_0\|_\infty\|H\|_{L^1(0,T)}\|\nu\|_{\rm TV}\). Each pulse sum on this horizon is finite. Hence \(T_Hw_\nu=\mathcal J((H_j*\nu)_j)\). Minkowski's inequality for integration against \(|\nu|\), in the Hilbert space \((L^2)^m\), gives
\[
 \|T_Hw_\nu\|_{\mathcal E}\le \|H\|_{\mathcal H_2}\|\nu\|_{\rm TV}.
\]
Equality is achieved at \(\nu=\delta_0\), whose input function is \(w_0\), not an impulse. This proves the exact induced equality with every delay isometric on both spaces.

## 2. Jointly Hilbert delay isometries force unbounded distortion

It suffices to treat scalar signals. Let \(b(t)=e^{-t}\mathbf1_{t\ge0}\), let \(A=T_b\ne0\), and let a delay \(a>0\) give Hilbert isometries \(S_{\mathcal D},S_{\mathcal E}\) satisfying \(AS_{\mathcal D}=S_{\mathcal E}A\) by convolution. Work initially over complex Hilbert spaces. Extend the two isometries to bilateral unitaries \(U_{\mathcal D},U_{\mathcal E}\) by their isometric direct limits, i.e. by completing the increasing unions of \(U_{\mathcal D}^{-n}\mathcal D\) and \(U_{\mathcal E}^{-n}\mathcal E\). The formula
\[
 \widetilde A(U_{\mathcal D}^{-n}w)=U_{\mathcal E}^{-n}Aw
\]
is consistent on overlaps by the intertwining relation, and gives a bounded intertwiner of the unitaries and their inverses. For every polynomial \(F\) with nonnegative powers,
\[
 \|F(U_{\mathcal E})\widetilde A\|=\|F(S_{\mathcal E})A\| .
 \tag{1}
\]
Indeed on the \(n\)-th dense-union component the operator value is the unitary translate by \(-n\) of \(F(S_{\mathcal E})Aw\), with input norm also preserved. The component \(n=0\) gives the reverse bound.

The unitary spectral measures satisfy \(E_{\mathcal E}(I)\widetilde A=\widetilde A E_{\mathcal D}(I)\) for Borel arcs \(I\), as follows from the intertwining and the spectral calculus. Thus for a finite partition of the circle into disjoint arcs, the norm of \(\widetilde A\) is the maximum of the norms of its corresponding diagonal spectral blocks. For each \(N\) partition into arcs of angular length at most \(1/(10N)\), pick a block of maximum norm, and let \(e^{i\theta}\) be its arc center. The polynomial
\[
 F_N(z)=N^{-1/2}\sum_{j=0}^{N-1}e^{-ij\theta}z^j
\]
has squared coefficient sum one and has \(|F_N|\ge\sqrt N/2\) on that arc (all the phases are within \(1/10\) radian of zero). By the spectral theorem and (1),
\[
 \|F_N(S_{\mathcal E})A\|\ge \frac{\sqrt N}{2}\|A\| .
 \tag{2}
\]
But this operator is convolution by \(h_N=\sum_j [z^j]F_N\,S_{ja} b\). Its kernel norms are bounded uniformly: the shift Gram entries are \(\langle S_{ia}b,S_{ja}b\rangle=\tfrac12 e^{-a|i-j|}\), whose row sums are bounded by \(\tfrac12(1+e^{-a})/(1-e^{-a})\). The Schur bound and unit coefficient norm give \(\|h_N\|_2^2\le \tfrac12(1+e^{-a})/(1-e^{-a})\), contradicting any fixed uniform upper bound by (2).

For a real Hilbert signal pair, complexify the spaces with their canonical Hilbert complexifications. A real operator has the same norm there (square the norms on real and imaginary parts), and delay isometries remain isometric. A uniform bound for real kernels implies one for complex kernels by splitting into real and imaginary parts and using the triangle and Cauchy–Schwarz inequalities, with a factor at most \(\sqrt2\). Thus the obstruction applies over the reals.

Finally, if the upper bound is assumed **only for real stable strictly proper rational kernels**, the delayed kernels can still be tested under the stated local embedding hypotheses. For any fixed \(\tau>0\), convolve \(b\) with the Erlang density of shape \(M\) and rate \(M/\tau\). This has a real stable strictly proper rational transfer, and gives kernels \(b*g_{M,\tau}\to S_\tau b\) in \(L^2\), by concentration of the Erlang variable at \(\tau\) and the strong \(L^2\) continuity of delays. The unshifted \(b\) needs no approximation. A fixed finite real linear combination of shifts is thus an \(L^2\)-limit of real rational kernels. The assumed upper bound on rational differences makes the corresponding operators Cauchy in operator norm, defining a bounded limit with the same bound. For every fixed \(w\in\mathcal D\) and \(T<\infty\), Young's inequality on the truncated causal convolution gives
\[
 \|(h_M-h)*w\|_{L^2(0,T)}
 \le \|h_M-h\|_{L^2(0,T)}\,\|w\|_{L^1(0,T)} .
\]
The continuous embedding of \(\mathcal E\) into local distributions identifies the operator limit with the actual convolution by \(h\). This establishes the requisite bound for the real finite delayed combinations, hence for complex combinations by complexification as above. Equation (2) is the contradiction in this rational-only setting as well.
