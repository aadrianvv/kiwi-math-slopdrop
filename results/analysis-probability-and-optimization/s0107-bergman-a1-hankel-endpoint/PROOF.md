# The big Hankel operator at the Bergman \(A^1\) endpoint

Research draft, 18 December 2026. Proposed proof, not externally refereed.

## 1. Exact questions and conclusions

[Perälä–Taskinen–Virtanen, §5 and Problem 7 in §6](https://www.mv.helsinki.fi/home/taskinen/toeplitz1/2010-06-16-ToeplitzProblems.pdf#page=15) ask about boundedness and compactness of the big Hankel operator \(H_a:A^1\to L^1\) on the disk. The narrower symbol question is explicitly repeated in [Taskinen–Virtanen, J. Operator Theory 68 (2012), p. 139, Remark 3.6](https://jot.theta.ro/jot/archive/2012-068-001/2012-068-001-006.pdf#page=9): does \(a\in\mathrm{BMO}^1_{\log}\) always imply boundedness? Their preceding Corollary 3.5 covers a decomposition with a bounded oscillation component only.

Use normalized area \(dA\) and the unweighted Bergman projection \(P\), interpreted for \(L^1\) inputs by its analytic integral, not as a bounded operator on \(L^1\). For any \(a\in L^1(dA)\), define \(H_a f=af-P(af)\) initially on polynomials. Define the explicit one-parameter symbol test
\[
 k_w(z)=\frac{(1-|w|^2)^2}{(1-\bar w z)^4},\qquad
 \Gamma_a(w)=\int_{\mathbb D}|a(z)k_w(z)-P(a k_w)(z)|\,dA(z).
 \tag{1}
\]
The integral can be infinite.

**Theorem.** For every \(a\in L^1\), \(H_a\) has a bounded extension \(A^1\to L^1\) if and only if \(\sup_w\Gamma_a(w)<\infty\). Moreover
\[
 \sup_w\Gamma_a(w)\le \|H_a\|\le 3\sup_w\Gamma_a(w).
\]
It has a compact extension if and only if it passes the boundedness test and \(\Gamma_a(w)\to0\) as \(|w|\to1\).

In particular, every \(a\in\mathrm{BMO}^1_{\log}\) generates a bounded \(H_a\), and every \(a\in\mathrm{VMO}^1_{\log}\) generates a compact one, with neither symbol assumed bounded. The logarithmic power is necessary for these blanket guarantees: for each \(0\le q<1\) some symbols with *vanishing* logarithm-to-the-\(q\) local oscillation give unbounded \(H_a\).

The generic reproducing-kernel idea and Bergman atomic decompositions are classical. [Attele (1992), Proposition 10](https://www.math.sci.hokudai.ac.jp/hmj/page/21-2/pdf/HMJ_21_2_1992_279-293.pdf#page=11) already treats conjugate-holomorphic symbols, and is also the input to the sharpness statement below. Reflexive-space and small Hankel criteria are different. A targeted search did not locate the above all-\(L^1\)-symbol test or a resolution of the explicitly repeated \(\mathrm{BMO}^1_{\log}\) question.

## 2. A complete kernel test, including the nonreflexive compactness converse

Write \(\varphi_w(z)=(w-z)/(1-\bar w z)\). Since \(k_w=(\varphi'_w)^2\), the measure \(|k_w|\,dA\) is exactly the pullback of \(dA\) under \(\varphi_w\). In particular \(\|k_w\|_1=1\). The weight-2 Bergman formula on polynomials gives the continuous atomic reconstruction
\[
 f(z)=3\int_{\mathbb D} f(w)k_w(z)\,dA(w).
 \tag{2}
\]
For example, integrate the kernel’s Taylor expansion against monomials: \(3\int_{\mathbb D}|w|^{2n}(1-|w|^2)^2dA(w)=6/[(n+1)(n+2)(n+3)]\), the reciprocal of the \(n\)-th binomial coefficient of \((1-\bar w z)^{-4}\). The integral is Bochner bounded on \(A^1\), and (2) extends by polynomial density.

If a bounded extension exists, the polynomials approximating each fixed \(k_w\) uniformly on the closed disk verify that it acts on \(k_w\) by (1). Indeed multiplication by \(a\) then converges in \(L^1\), \(P\) converges at each interior point by the bounded evaluation kernel, and the convergent operator images have a subsequence converging almost everywhere. This proves the first norm inequality.

Conversely let \(M=\sup\Gamma_a<\infty\). The functions \(G_w=a k_w-P(a k_w)\) form a strongly measurable \(L^1\)-valued function of \(w\) (the defining scalar function is jointly measurable and \(L^1\) is separable). For a polynomial \(f\), truncate (2) at \(|w|\le R<1\) and call its value \(f_R\). Rotational integration shows that \(f_R\) is a polynomial of degree at most \(\deg f\), with coefficients tending to those of \(f\). Because \(k_w\) is uniformly bounded for \(|w|\le R\), Fubini at each interior point gives
\[
 3\int_{|w|\le R} f(w)G_w\,dA(w)=a f_R-P(a f_R).
\]
The left side converges in \(L^1\), its norm bounded by \(3M\|f\|_1\). The right side converges pointwise almost everywhere to \(H_a f\), since \(f_R\to f\) uniformly on the closed disk. Thus it is the same \(L^1\) limit. Density gives the extension and representation \(H_a f=3\int f(w)G_w\,dA(w)\) on all \(A^1\).

For sufficiency of compactness, \(w\mapsto k_w\) is continuous as an \(A^1\)-valued function on each compact subdisk, so \(w\mapsto G_w=H_a k_w\) is also continuous there. The truncated integral in (2) with \(G_w\) in place of \(k_w\) can be approximated in operator norm by finite-rank integral sums, and the complementary operator norm is bounded by \(3\sup_{|w|>R}\Gamma_a(w)\).

For necessity, suppose \(H_a\) is compact and let \(|w_j|\to1\). On a subsequence \(G_{w_j}\to G\) in \(L^1\). The product \(a k_{w_j}\to0\) in \(L^1\) on compact subdisks by uniform decay of \(k_{w_j}\) there; consequently \(P(a k_{w_j})\to-G\) locally in \(L^1\). Analyticity of the local \(L^1\) limit follows by the analytic mean-value estimate, so \(G\in A^1\). On the other hand \(P G_w=0\) for each \(w\), since \(a k_w\) and \(P(a k_w)=a k_w-G_w\) both belong to \(L^1\), and \(P\) reproduces integrable analytic functions. Evaluations of \(P\) are continuous on \(L^1\), giving \(P G=0\), hence \(G=0\). This works for every convergent subsequence of the relatively compact image, so \(\Gamma_a(w_j)\to0\). It does not assume that boundary atoms are weakly null on \(A^1\).

## 3. The logarithmic symbol question

Put \(L(z)=1+\log(1/(1-|z|^2))\); this is equivalent to the source’s weight. Use hyperbolic distance \(\beta(z,w)=\operatorname{artanh}|\varphi_w(z)|\), and any fixed positive radius \(r_0\) in the local oscillations/averages. [Taskinen–Virtanen, Proposition 2.2 and Remark 2.3](https://jot.theta.ro/jot/archive/2012-068-001/2012-068-001-006.pdf#page=5) give
\[
 \mathrm{BMO}^1_{\log}=\mathrm{BO}_{\log}+\mathrm{BA}^1_{\log},
 \qquad
 \mathrm{VMO}^1_{\log}=\mathrm{VO}_{\log}+\mathrm{VA}^1_{\log}.
\]
Here \(b\in\mathrm{BO}_{\log}\) is continuous, with \(L(z)|b(z)-b(u)|\) uniformly bounded for \(\beta(z,u)\le r_0\); \(g\in\mathrm{BA}^1_{\log}\) has \(L(z)\) times its local average of \(|g|\) uniformly bounded. The vanishing versions require the corresponding quantities to tend to zero at the boundary. The earlier work already handles the \(\mathrm{BA}^1_{\log}\) boundedness piece; we record a direct proof for both pieces.

Integration in \(z\) of \(|1-z\bar u|^{-2}\) gives \(-\log(1-|u|^2)/|u|^2\), continuously extended at zero. Consequently
\[
 \|P h\|_1\le C\int L(u)|h(u)|\,dA(u).
 \tag{3}
\]
For \(g\in\mathrm{BA}^1_{\log}\), the positive measure \(d\mu=L|g|\,dA\) has \(\mu(D_\beta(z,r_0))\le C |D_\beta(z,r_0)|\); this uses comparability of \(L\) on fixed-radius balls. Such a measure satisfies \(\int|f|d\mu\le C'\int|f|dA\) for analytic \(f\). Indeed, the submean bound for \(|f|\) on a Euclidean ball of radius comparable to \(1-|z|\) contained in \(D_\beta(z,r_0)\), followed by Fubini, reduces the assertion to the displayed mass bound, since equal-radius hyperbolic balls with neighboring centers have comparable areas. Apply this to \(k_w\) and then (3) to bound \(\Gamma_g(w)\) uniformly. If \(g\in\mathrm{VA}^1_{\log}\), the same Carleson constant for the restriction of \(\mu\) outside \(R\mathbb D\) tends to zero as \(R\to1\), because the centers of fixed-radius balls intersecting this outside set must themselves approach the boundary. The compact-interior integral of \(|k_w|\) tends to zero as \(|w|\to1\), so \(\Gamma_g(w)\to0\) as well.

For \(b\in\mathrm{BO}_{\log}\), subtract the constant \(b(w)\) from the symbol on the whole atom; it contributes zero to \(H_b k_w\). Equation (3) gives
\[
 \Gamma_b(w)\le C\int_{\mathbb D} L(z)|b(z)-b(w)|\,|k_w(z)|\,dA(z).
 \tag{4}
\]
Write \(d=\beta(w,z)\). The elementary formula \(L(z)=1+2\log\cosh(\beta(0,z))\) makes \(L\) \(2\)-Lipschitz for \(\beta\). Join \(w,z\) by a hyperbolic geodesic with at most \(C_{r_0}(1+d)\) steps of length at most \(r_0/2\). If \(4d\le L(w)\), throughout this chain \(L\ge L(w)/2\) and \(L(z)\le 3L(w)/2\). Thus the product in (4) is at most \(C(1+d)\|b\|_{\mathrm{BO}_{\log}}\). Otherwise use \(L(z)\le6d\) and bound each raw oscillation by the seminorm, obtaining in both cases
\[
 L(z)|b(z)-b(w)|\le C_{r_0}(1+d)^2\|b\|_{\mathrm{BO}_{\log}}.
 \tag{5}
\]
Changing variables \(z=\varphi_w(u)\) in (4) turns its measure into \(dA(u)\) and \(d\) into \(\operatorname{artanh}|u|\); the majorant (5) is integrable. Hence \(\Gamma_b\) is uniformly bounded. If \(b\in\mathrm{VO}_{\log}\), for each fixed \(u\) the chain has bounded hyperbolic length and all its vertices approach the boundary as \(|w|\to1\). The first-case bound above then tends to zero, with a tail vanishing seminorm instead of the full one. Dominated convergence gives \(\Gamma_b(w)\to0\). This proves both endpoint assertions.

For example \(b(z)=\log\log(e^e+L(z))\) is unbounded and in \(\mathrm{VO}_{\log}\); this follows from the mean-value theorem and the fixed-radius Lipschitz bound on \(L\). It cannot be written as a bounded symbol plus a \(\mathrm{BA}^1_{\log}\) symbol, since its hyperbolic local averages tend to infinity uniformly, and the latter summand’s local averages tend to zero. Also \(M_b\) is unbounded on \(A^1\to L^1\), since \(\int b(z)|k_w(z)|dA(z)\to\infty\) by the same automorphism change and Fatou. Thus \(T_b\) is unbounded while \(H_b\) is compact, so the new Hankel assertion does not assert boundedness of the Toeplitz operator with an unbounded symbol.

## 4. Sharpness among powers of the logarithm

Fix \(0\le q<q'<1\), choose \(C>2e\), and put \(F(z)=[\log(C/(1-z))]^{1-q'}\) with analytic branches on the right half-plane. This function belongs to \(A^2\), and with \(\delta=1-|z|\) and \(R=|1-z|/\delta\ge1\),
\[
 (1-|z|^2)|F'(z)|\le \frac{C_{q'}}{R\, [\log(C/|1-z|)]^{q'}}
       \le C'_{q'} L(z)^{-q'} .
\]
For the second inequality, \(L(z)\le C_1+\log(C/|1-z|)+\log R\), the middle logarithm is bounded below by one, and \(\sup_{R\ge1}(1+\log R)^{q'}/R<\infty\). Integration along bounded-length hyperbolic segments, where \(L\) is comparable, shows that \(a=\bar F\) has vanishing \(L^q\)-weighted local oscillation and thus vanishing weighted mean oscillation as well. But along \(z=r\uparrow1\), the logarithmic Bloch quantity \((1-r^2)L(r)|F'(r)|\) grows as a constant times \(L(r)^{1-q'}\). Attele’s conjugate-holomorphic criterion therefore makes \(H_{\bar F}\) unbounded. This is sharpness of the uniform symbol-class hypothesis, not necessity of that hypothesis for each individual symbol.
