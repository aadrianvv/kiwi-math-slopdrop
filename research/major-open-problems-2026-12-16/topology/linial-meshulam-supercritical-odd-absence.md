# Odd torsion is absent at every fixed supercritical density in dimension three

**Theorem.** For every fixed $c>c_3^*$, with high probability $H_2(Y_3(n,c/n);\mathbb Z)$ has no odd-primary torsion, simultaneously over all odd primes. This is a fixed-density theorem for the original random sample. It does not assert absence of 2-primary torsion, a law at $c=c_3^*$, or simultaneity over the entire birth process.

The new input is the all-prime quantitative rank-drop theorem below. The characteristic-independent leading Betti asymptotics used to turn this into exact absence are due to [Shuyang Xu, Theorem 7.1, pp. 15–16, version 3](https://zenodo.org/records/25005834) (December 9, 2026). The rational shadow law is due to [Linial and Peled, Theorem 1.4](https://arxiv.org/abs/1410.1281). We write $c_3=c_3^*$ throughout.

**Rank-drop theorem.** Fix \(c>c_3\). There exist \(\eta_0>0\) and \(a>0\), depending only on \(c\), such that for any fixed \(0<\eta<\eta_0\), coupling
\(X_0=Y_3(n,(c-\eta)/n)\subset X_1=Y_3(n,c/n)\) by iid uniform top-face birth marks, with high probability
\[
  \Delta_p(X_1)>0\quad\Longrightarrow\quad
  \Delta_p(X_0)-\Delta_p(X_1)\ \ge\ a\eta n^3 .
 \tag{1}
\]
Here \(\Delta_p=R_{\mathbb Q}-R_{\mathbb F_p}\) is the \(p\)-rank of the integral torsion group in \(H_2\), computed from the boundary matrix. The event in (1) holds simultaneously **for all odd primes**. The all-prime step uses a conditional prime list only for the adapted reveal, followed by deterministic-cutoff pairwise contrast concentration, not unconditional concentration at an adaptively selected prime.

The rank-drop statement itself does not use any normalized rank theorem. In particular, normalized agreement at the lower density $c-\eta$ would suffice for exact absence, even if it were only known separately for every fixed prime. The proof of the unconditional statement using Xu's theorem is in §4.

## 1. A fixed endpoint detector gives many older rational-shadow but final \(p\)-unshadowed faces through some vertex

Use the quantitative argument of the [odd-shadow saturation note](linial-meshulam-odd-shadow-saturation.md), evaluated in \(X_1\) at density \(c/n\). For any odd-prime detector in \(X_1\), restrict it to the retained rows after integral elimination of all small acyclic \(P_K\)-components, then gauge-minimize the retained representative by lower coboundaries. The torsion evaluation remains nonzero. The two cone estimates and uniform star-error bound there show either \(\ge \gamma n^4/100\) global rational-shadow violations with no \(P_K(X_1)\) facet, or \(\ge\gamma n^3/10\) violations in a single such vertex star, for a constant \(\gamma=\delta_c/4000>0\). In the global case sum vertex incidences and obtain one star with at least \(4(\gamma n^4/100)/n\) violations. Thus writing \(N=\binom{n-1}{3}\), in either case there are at least \(bN\) violations through some \(v\), where \(b=\gamma/100\) is a safe fixed constant. The quantitative proof needs the vertex-uniform shadow bound and residual heavy-vertex theorem, not the conclusion of absence after full shadow closure.

Interpret these faces in the actual original matrix. A residual functional lifts back to a functional on the original cokernel by composing the integral splitting with projection onto the residual summand. Any face with no portable facet is unchanged by the row and column eliminations, so its evaluation on the lifted functional is the same. A nonzero evaluation on a cocycle forces the candidate outside the closed \(\mathbb F_p\)-shadow of \(X_1\). Thus the \(bN\) candidates are outside that shadow.

Take \(\eta_0>0\) so \(c-\eta_0>c_3\) and, for \(0<\eta<\eta_0\), both
\[
 0\le \rho(c-\eta)-\rho(c)<b/4096,\qquad
 4(t_{c-\eta}-t_c)<b/4096,
 \qquad \rho(u)=1-(1-t_u)^4 .
\]
This follows from continuity of the supercritical Poisson root. For a fixed such \(\eta\), choose the one common fixed \(K\) large enough for the final saturation calculation, for vertex-star localization at both \(c-\eta\) and \(c\) to error \(<b/4096\) in each star, and for all local primitive baseline expectations below. The same capped fixed-radius count from [shadow localization §2](linial-meshulam-star-shadow-localization.md) bounds the number of tetrahedra through any \(v\) whose mask changes from having a \(P_K(X_0)\) facet to having none in \(P_K(X_1)\) by \(bN/16\), simultaneously. Indeed both endpoints are homogeneous here, expectations are bounded by \(4(t_{c-\eta}-t_{K}(c)+o(1))N\) by root portability monotonicity, capped overflow can be made arbitrarily small, and the per-face-bit Lipschitz bound is \(O(n)\) giving an \(\exp[-\Omega(n)]\) tail at scale \(N\). Choose \(K\) before the cap.

Accordingly after discarding all losing a portable mask and all initially all-nonportable faces outside the rational shadow of \(X_0\), at least \(bN/2\) of the stated final violations in that star already lie in \(S_{\mathbb Q}(X_0)\), yet are outside \(S_{\mathbb F_p}(X_1)\). This uniform event does not require the witness star to be chosen in advance.

## 2. Vertex-only sprinkle forces a large local contrast

Let \(I\) be the increment faces \(X_1\setminus X_0\), \(I_v=\{\alpha\in I:v\in\alpha\}\), and \(W_v=X_1\setminus I_v\). For each \(v\) put \(M_v=|I_v|\), with mean \(\mu_v=\eta N/n\), and define rank gains \(R_F^v=R_F(X_1)-R_F(W_v)\). Conditional on \(W_v,M_v\), the \(v\)-increment has uniform without-replacement order among initially absent \(v\)-faces. The actual mark construction is valid because \(X_0\) on the \(v\)-faces is exactly \(W_v\) there. For the death hit test we may also reveal the global \(X_0\) at the start; this only additionally splits the already revealed outside-\(v\) faces by their timestamps, independent of all unrevealed \(v\)-faces.

During this reveal a *death hit* adds a face in \(S_{\mathbb Q}(X_0)\) but outside the current closed \(\mathbb F_p\)-shadow. Such a face increases rank over \(\mathbb F_p\) only, since \(X_0\) is contained in every state. If the endpoint supplies the \(bN/2\) violations at \(v\) from §1, all those faces are absent and outside the \(\mathbb F_p\)-shadow throughout the reveal by monotonicity, and are in \(S_{\mathbb Q}(X_0)\). Hence along every such path the predictable conditional hit probabilities are \(\ge b/2\) at each step. This is a pathwise restriction on the probabilities, not conditioning future draws on the final set. Azuma for hits minus their probabilities gives at least \(bM_v/4\) actual hits on that path except with probability \(e^{-\Omega_b(M_v)}\). The event \(M_v\ge\mu_v/2\) holds uniformly outside an \(e^{-\Omega(n^2)}\) tail. For the prime union, the only relevant primes divide torsion in the row cokernel of the already revealed \(W_v\). Indeed a candidate in \(S_{\mathbb Q}(X_0)\) belongs to \(S_{\mathbb Q}(W_v)\), and if \(W_v\)'s rational and mod-\(p\) ranks agree then a rational basis with full-rank minor invertible modulo \(p\) expresses every integral rational-span vector with coefficients in \(\mathbb Z_{(p)}\). Its reduction is therefore in \(S_{\mathbb F_p}(W_v)\subseteq S_{\mathbb F_p}(X_1)\), contradicting the chosen candidate. The relevant prime list is measurable in the initial conditioning and contains \(O(n^3)\) primes by Hadamard: the product of nonzero Smith entries is at most \(2^{\binom n3}\) since each boundary column has norm 2. Union the conditional Azuma estimates over those primes, then the unconditional estimates over \(v\). This simultaneously proves the death-hit conclusion for every odd-prime detector supplying the older rational-shadow witnesses.

A *birth step* with rank over \(\mathbb Q\) only increases the defect \(\Delta_p\) by one. It cannot be one of the baseline primitive increments \(B_v\) from the [star-shadow localization proof](linial-meshulam-star-shadow-localization.md): an integer cocycle evaluates \(\pm1\), so that step increases both ranks, in every characteristic. Thus the number of birth steps during the star reveal is at most \(R_{\mathbb Q}^v-B_v\). By exactly (2)–(3) and their capped rare-bit concentration in that note, uniformly for all \(v\) with probability \(1-o(1)\),
\[
        R_{\mathbb Q}^v-B_v\le b\mu_v/32,\qquad
        R_{\mathbb Q}^v\ge B_v\ge\mu_v(\rho(c)-b/256).
 \tag{2}
\]
In fact choose local expected baseline loss \(<b/4096\) by large fixed \(K,D\); the \(\rho(c-\eta)-\rho(c)\) gap is \(<b/4096\) by choice, and the tail bound at a fixed small multiple of \(\mu_v\asymp n^2\) is \(\exp[-\Omega(n)]\), since rank and baseline have constant Lipschitz and \(O(n^3)\) rare-bit variance. On a violating star, at least \(b\mu_v/8\) death hits minus at most \(b\mu_v/32\) birth steps therefore give the safe local bound
\[
             L_p(v):=R_{\mathbb F_p}^v-R_{\mathbb Q}^v
                              \ \ge b\mu_v/16 .                \tag{3}
\]

## 3. Exchangeability plus a basis bound turns one local contrast into a global drop

First the local-drop bound (3) forces a **deterministic exponential prime cutoff**. Indeed \(L_p(v)=\Delta_p(W_v)-\Delta_p(X_1)\le\Delta_p(W_v)\). Hadamard as above gives \(\Delta_p(W_v)\log p\le\binom n3\log2\), while \(b\mu_v/16\ge b\eta n^2/112\) for large \(n\). Hence any prime satisfying (3) is at most \(\exp(20n/(b\eta))\).

The concentration variable is the **pair contrast** \(L_p(v)-L_p(w)\) for distinct specified \(v,w\), not either local contrast separately. Condition on all face interval bits supported entirely outside \(\{v,w\}\). A transposition of \(v,w\) fixes those outside bits, preserves the joint law of the unexposed interval bits, and negates this pair contrast. It therefore has conditional mean zero for each fixed prime \(p\), without conditioning on a prime learned from the sample. Equivalently \(X_1\)'s rank terms cancel and this contrast is the signed difference of the two field ranks on \(W_v,W_w\). This variable is Lipschitz with a fixed constant per bit. Only \(O(n^3)\) independently sampled potential faces contain \(v\) or \(w\), each with nonabsent probability \(c/n\). Conditional variance bound for bounded-difference concentration is consequently \(O(n^2)\), not \(O(n^3)\). Applying the rare-bit Doob/Freedman bound at a fixed multiple \(b\mu_v/32\asymp n^2\) gives
\[
                 \Pr(|L_p(v)-L_p(w)|>b\mu_v/32)
                                     \le e^{-\Omega_{b,c,\eta}(n^2)} .
\]
This exponential tail permits a union over all vertex pairs and over the **deterministic** prime cutoff of size at most \(\exp(20n/(b\eta))\). Combining with (3), for the prime of any endpoint detector,
\[
                              L_p(v)\ge b\mu_v/32
                      \quad\text{for every }v.                 \tag{4}
\]

A deterministic basis-extension inequality over any field \(F\) gives
\[
             \sum_v R_F^v\le 4(R_F(X_1)-R_F(X_0)).
 \tag{5}
\]
Indeed extend an \(X_0\)-basis to an \(X_1\)-basis. Removing \(I_v\) loses at most the number of these basis faces in \(I_v\), and each added basis tetrahedron is counted four times. Put \(\mu=\eta\binom n4/n\), the mean total number added; \(n\mu_v=4\mu\). The global rational rank increase is at most \(\mu(\rho(c-\eta)+o(1))\) in expectation by the same rank increment comparison to \(X_0\) as in §2. It also concentrates at \(\mu\) scale by constant bitwise Lipschitz and rare-bit variance \(O(n^3)\). Thus it is at most \(\mu(\rho(c)+b/256)\) with high probability. Combining (2), (4) and (5) over \(\mathbb F_p\) shows
\[
\begin{aligned}
 \Delta_p(X_0)-\Delta_p(X_1)
  &=\big(R_{\mathbb F_p}(X_1)-R_{\mathbb F_p}(X_0)\big)
      -\big(R_{\mathbb Q}(X_1)-R_{\mathbb Q}(X_0)\big)\\
  &\ge\mu\big(\rho(c)-b/256+b/32\big)
             -\mu\big(\rho(c)+b/256\big)\\
  &\ge b\mu/64 .
\end{aligned}
\]
Since \(\mu\ge\eta n^3/25\) at large \(n\), (1) follows, for example with \(a=b/2000\). All needed checks are uniform across odd primes by the two different unions: the initial measurable prime list for §2's adapted reveal, and the deterministic exponential cutoff for the square-exponential pair contrast concentration of §3. They are not interchangeable. No normalization theorem was used in the rank-drop implication (1).

## 4. From normalized rank agreement to exact absence

Fix one eligible $\eta$ and write $u=c-\eta$. For a field $F$, $\dim_F H_3(Y_3(n,u/n);F)$ is the number of sampled tetrahedra minus the rank of the top boundary, because there are no 4-faces. Xu's Theorem 7.1 gives the same limiting top Betti number after division by $\binom n3$ for $F=\mathbb Q$ and $F=\mathbb F_p$, for each fixed $p$. Hence $n^{-3}\Delta_p(X_0)\to0$ in probability. No rate from the normalized theorem is needed. The extension to all primes can either be read from Xu's simultaneous statement or seen directly: for $p>P$ the deterministic maximal-minor bound gives $n^{-3}\Delta_p(X_0)\le(\log 2)/(6\log P)$, while the finitely many $p\le P$ are covered by the fixed-field convergence. Thus $n^{-3}\sup_p\Delta_p(X_0)\to0$ in probability. On the high-probability rank-drop event (1), any nonzero odd $\Delta_p(X_1)$ would force $\Delta_p(X_0)\ge a\eta n^3$, a contradiction. Finally, the odd-primary torsion of the boundary cokernel equals that of $H_2$: the quotient by $H_2$ is the free image of the next boundary map. This proves the theorem.

**Prior and scope.** Xu's result alone controls the rank defect on the Betti scale; it does not rule out even a single odd-primary cyclic summand. The quantitative rank-drop mechanism and its two distinct prime unions give that exact consequence here. This improves the fixed-density scope of the earlier [high-density odd-vanishing theorem](linial-meshulam-high-density-consolidated.md) in dimension three, without upgrading that paper's process-uniform assertion to this new range. The numerical and heuristic torsion-burst setting appears in [Kahle–Lutz–Newman–Parsons](https://arxiv.org/abs/1710.05683); no global torsion-burst law is claimed.
