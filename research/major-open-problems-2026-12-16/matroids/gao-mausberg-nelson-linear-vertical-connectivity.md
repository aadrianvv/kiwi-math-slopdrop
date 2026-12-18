# The sharp linear vertical-connectivity threshold for random representable matroids

Research draft, 18 December 2026, independently checked internally; not externally refereed. Fix a prime power \(q\), and let \(M_m\) be the column matroid of the first \(m\) independent uniform vectors of \(\mathbb F_q^n\). Write \(H(u)=-u\log u-(1-u)\log(1-u)\), with natural logarithms.

**Theorem.** For \(k=k(n)\) with \(k/n\to t\in(0,1)\), the first time \(\tau_k\) when \(M_m\) becomes vertically \(k\)-connected satisfies
\[
\frac{\tau_k}{n}\ \longrightarrow\ 1+\alpha_q(t)
\quad\text{in probability},
\]
where \(\alpha_q(t)>t\) is the unique root on \([t,\infty)\) of
\[
F_q(t,\alpha)=(1+\alpha)H\!\left(\frac{t}{1+\alpha}\right)
+t\log(q-1)-\alpha\log q=0. \tag{1}
\]
One may start the hitting time at full rank, or at \(m=2\); the two agree with high probability. The choice avoids the vacuous separation-free singleton.

**Stronger local assertion.** At fixed \(m/n\to 1+\alpha\) with \(\alpha>0\), let \(s=s_q(\alpha)\) be the unique root of \(F_q(s,\alpha)=0\) with \(0<s<(1-q^{-1})(1+\alpha)\). If \(s<1\), then with probability \(1-\exp(-\Omega(n))\), the vertical connectivity of \(M_m\) is **exactly** its minimum cocircuit size (the minimum nonzero Hamming weight of the row code). Moreover every vertical separation of order at most \((s+\eta)n\), for some fixed \(\eta>0\), can be saturated to a hyperplane and an independent cocircuit without increasing its order. This transfers the existing lattice minimum-distance law of random linear codes to these vertical connectivities, and, near (1), to the one-time CDF of the hitting time; no new independent-code fluctuation theorem is claimed.

This answers the explicit question on the asymptotic linear-\(k\) hitting time immediately following Theorem 19(b) in [Gao–Mausberg–Nelson, arXiv:2404.17024v1 (April 2024), §1.3](https://arxiv.org/html/2404.17024v1#S1.SS3), also in the [published 2026 version](https://doi.org/10.1016/j.jctb.2026.07.004). Equation (1) is precisely their lower-curve equation, not a new lower estimate. Their §1.3 credits the nonmatching linear upper to [Kelly–Oxley 1984, Theorem 4.5](https://www.math.lsu.edu/~oxley/kelly_oxley_84.pdf#page=7) and the fixed-\(k\) law to Kordecki–Łuczak. Their Theorem 19(a) already treats \(k\to\infty\), \(k=o(n)\); it is not claimed anew. The structural upper below retains the exact outside-hyperplane factor and rules out higher codimensions and dependent outside sets. It does not address the separate regime \(k/n\to1\), the first time when no vertical separation at all exists, or critical number.

## 1. Vertical separations and the cocircuit rate

For a full-rank column matroid of rank \(n\), any partition with both sides of ranks \(x,y<n\) yields a vertical separation of order \(x+y-n+1\): this integer is positive and is at most \(x,y\). Conversely each vertical separation of order \(\ell\) has both ranks \(<n\) and \(x+y-n+1\le\ell\), by the defining requirements \(\min(x,y)\ge\ell\) and \(x+y-n\le\ell-1\). Thus minimize \(x+y-n+1\) over partitions with both sides nonspanning.

For a hyperplane \(W\) the outside columns are the support of a row functional killing \(W\). The minimum of such positive support sizes in a full-rank representation is the minimum cocircuit size. Indeed if the inside columns do not span their hyperplane, enlarge their span to a hyperplane spanned by ground-set columns (extend a basis by ground-set columns through rank \(n-1\)); its complement is no larger. Conversely the complement of each rank-\((n-1)\) flat is a cocircuit. If the minimum support size \(D<n\), any minimizing cocircuit gives a partition with \(y=n-1\), \(x\le D<n\), so \(\kappa(M_m)\le D\).

For \(m/n\to 1+\alpha\) the whole matrix has rank \(n\) except with probability at most \((q^n-1)q^{-m}\). For each projective nonzero row vector \(u\), the string \((u\cdot v_i)_{1\le i\le m}\) has independent uniform entries. Two distinct projective choices have independent strings, since their row forms are independent. The expected number with exact weight \(a\), \(a/n\to s_0\in(0,1+\alpha)\), is
\[
\frac{q^n-1}{q-1}\binom ma (q-1)^a q^{-m}
=\exp(nF_q(s_0,\alpha)+o(n)). \tag{2}
\]
A union bound below the entropy root and the pairwise-independent second moment above it imply \(D/n\to s_q(\alpha)\), with exponential error outside any fixed neighborhood of \(s_q(\alpha)\). Indeed the profile is strictly increasing on \(0<s_0<(1-q^{-1})(1+\alpha)\), negative at zero and equal to \(\log q\) at the upper endpoint. Sum over at most \(m+1\) weights for the lower tail; for the upper tail choose one nearby weight strictly above the root, whose count has variance at most its exponentially large mean.

When \(s=s_q(\alpha)<1\), one has \(\alpha>s\). If \(\alpha\ge1\) this is immediate. Otherwise \(F_q(\alpha,\alpha)>0\), because \(H(u)/u>2\log2\) on \(0<u<1/2\), and \(\alpha/(1+\alpha)<1/2\); meanwhile \(\alpha<(1-q^{-1})(1+\alpha)\). In particular \(s/(1+\alpha)<1/2\). At the root,
\[
(1+\alpha)H\!\left(\frac{s}{1+\alpha}\right)>2s\log\!\left(\frac q{q-1}\right),\qquad
2(\alpha-s)\log q>(1+\alpha)H\!\left(\frac{s}{1+\alpha}\right). \tag{3}
\]
The second follows from the first and (1). The first uses the same strict entropy inequality, which also follows directly by differentiating \(H(u)/u\), derivative \(\log(1-u)/u^2<0\).

## 2. Saturation and uniform rank costs

Choose the larger-rank side \(B\) of a vertical separation and let \(W=\operatorname{span}(B)\), with dimension \(y=n-j<n\). Move into \(B\) every sample column in \(W\). This does not change its rank; it can only decrease the other rank \(x\), which is still at least \(j\) because the full matrix spans. Thus both sides remain nonspanning, and their separation order cannot increase. The new \(A\) is exactly the outside set of \(W\); it has size \(a\) and rank \(x\le y\). A separation of order at most \(Tn\) reduces to
\[
x-j+1\le Tn,\qquad j\le x\le n-j,\qquad x\le a. \tag{4}
\]
We bound the probability of such a saturated partition with rank \(x\), allowing rank at most \(x\) outside in the probability event.

There are at most \(C_q q^{j(n-j)}\) choices of \(W\). For a fixed \(W\) and fixed set of \(a\) outside indices, the other columns fall in \(W\) at cost \(q^{-j(m-a)}\). Without using the outside condition on these \(a\) columns, their rank is at most \(x\) with probability at most \(C_q q^{-(n-x)(a-x)}\), by choosing an \(x\)-subspace and asking all \(a\) independent uniform vectors to lie there. The upper bound after the \(\binom ma\) choices is therefore
\[
C_q^2\binom ma q^{-j(m-n-(x-j))-(n-x-j)(a-x)}. \tag{5}
\]
The sign of the second term is favorable because \(x\le n-j\).

For \(j=1\), retain the outside condition exactly. In coordinates with \(W=\{v:v_1=0\}\), every outside column after division by its first coordinate is \((1,z_i)\), where the \(z_i\) are independent uniform vectors of \(\mathbb F_q^{n-1}\). Conditional on \(z_1\), the \(a-1\) differences \(z_i-z_1\) are independent uniform. Thus conditionally on being outside the probability of rank at most \(x\) is at most \(C_q q^{-(n-x)(a-x)}\), by the same rank count in dimension \(n-1\) with threshold \(x-1\). The hyperplane bound with outside probability \((1-1/q)^a\) is
\[
C'_q \binom ma (q-1)^a q^{-(m-n+1)} q^{-(n-x)(a-x)}. \tag{6}
\]
Here \(a\ge x\ge j\ge1\), so the normalization uses an actual first outside column. These counts need no conditioning on the span of inside columns equaling \(W\); ignoring that requirement only enlarges them.

## 3. Eliminating all noncocircuit low-order partitions

Fix \(\alpha>0\) with \(s=s_q(\alpha)<1\). Choose \(\eta>0\) so small that \(s+2\eta<\min(1,\alpha,(1+\alpha)/2)\) and, by (3) and continuity,
\[
 2(\alpha-s-\eta)\log q>(1+\alpha)H((s+2\eta)/(1+\alpha)),
 \quad
 F_q(s+2\eta,\alpha)<\tfrac12(1-s-\eta)\log q. \tag{7}
\]
Use (4) with \(T=s+\eta\). All \(o(n)\) changes in \(m\), thresholds and rounding may be absorbed in the fixed strict inequalities.

For \(j\ge2\), take a fixed integer \(J\) sufficiently large that \(J(\alpha-T)\log q>(1+\alpha)\log2\). When \(j\ge J\), (5) is exponentially small uniformly after summing over \(a,x,j\), since \(x-j\le Tn\), the second exponent in (5) is nonpositive, and \(\binom ma\le2^m\). When \(2\le j<J\), \(x\le Tn+O(1)\). For \(a\le(s+2\eta)n\) the first inequality in (7) makes (5) exponentially small by the entropy upper bound at \(s+2\eta\), which bounds all smaller \(a\) there. If \(a>(s+2\eta)n\), both \(a-x\) and \(n-x-j\) are of linear order (since \(T<1\)), so the second term yields an overwhelmingly small bound. There are only polynomially many triples of integer parameters.

For \(j=1\) and dependent outside set \(a>x\), use (6). If \(a\le(s+2\eta)n\), the exponential rate before the final rank factor is at most \(F_q(s+2\eta,\alpha)\), by monotonicity of that profile below \((1+\alpha)/2\). The rank factor costs at least \((1-s-\eta)n\log q\) (up to rounding) since \(a-x\ge1\) and \(x\le Tn\). The second inequality in (7) leaves an exponential saving. If \(a>(s+2\eta)n\), again the rank factor is quadratic-order in the exponent. Thus no such partition occurs except with exponentially small probability.

Every saturated low-order partition is consequently \(j=1,\ a=x\). Its inside span is a hyperplane and its outside set an independent cocircuit, of size and separation order \(x\). Since the minimum cocircuit lies below \(Tn<n\) with exponentially high probability by (2), the deterministic upper \(\kappa\le D\) from §1 applies, and every separation of order at most \(D\) saturates without reducing below \(D\). Hence \(\kappa(M_m)=D\) exactly, proving the stronger assertion.

## 4. Hitting times and exact prior scopes

For fixed \(0<t<1\), \(F_q(t,t)>0\), and for \(\alpha\ge t\)
\[
\partial_\alpha F_q(t,\alpha)=\log\!\left(\frac{1+\alpha}{1+\alpha-t}\right)-\log q<0 .
\]
Also \(F_q(t,\alpha)\to-\infty\) as \(\alpha\to\infty\). This proves the unique root in (1). At that root \(t<(1+\alpha)/2\) and \(t<1\), so for \(\alpha\) a fixed sufficiently small amount below or above the root, \(s_q(\alpha)\) is respectively below or above \(t\), stays below \(1\), and the hypotheses of §3 apply. In a fixed neighborhood of \(\alpha_q(t)\) all exponential separations used above can be chosen uniform by selecting the margins at the root and shrinking the neighborhood. Full rank is achieved by both such times with high probability.

Vertical connectivity cannot decrease once full rank is achieved: restricting a later pair of nonspanning parts to an earlier full-rank restriction leaves both parts nonspanning and decreases or preserves the sum of ranks, hence cannot increase the separation order. For the early convention, take \(f=\lfloor\log\log n\rfloor\) (for large \(n\)). With probability \(1-o(1)\) the first \(n-f\) columns are independent, giving vertical connectivity one for \(2\le m\le n-f\); rank is \(n\) by \(m=n+f\). All intermediate prefixes have corank at most \(2f\) on this event. Conditional on its rank, an iid matrix's row space is uniform by coordinate \(\mathrm{GL}_m(\mathbb F_q)\)-invariance. A uniform dual space of dimension \(d\le2f\) can be obtained by conditioning an iid \(d\) by \(m\) generator on full rank (probability \(1-o(1)\) uniformly). Its chance of having no zero column is at most \((1-q^{-d})^m/(1-o(1))\), since the unconditioned columns are independent. A zero dual column means a coloop of the matroid. Union bound over the \(O(f)\) prefixes and all \(d\le2f\) gives a coloop at all these intermediate prefixes a.a.s., hence vertical connectivity one (remaining rank is positive). This directly gives the same early monotonicity convention as Gao–Mausberg–Nelson Theorem 16(a), aside from the vacuous singleton. Monotone bracketing at the two fixed-aspect times now gives the asserted hitting time.

For clarity about the stronger transfer, for any \(m/n\to1+\alpha_q(t)\) and \(k/n\to t\), the difference between \(\Pr(\tau_k\le m)\) and the probability that a uniform \(n\)-dimensional length-\(m\) code has minimum distance at least \(k\) tends to zero. With the post-full-rank hitting convention its error is exponentially small. This follows from the real random-matroid event above, not just equality of the entropy roots. The primary coding distribution input, if desired, is [Hao–Huang–Livshyts–Tikhomirov, Theorem 1.1 and Proposition 2.2](https://arxiv.org/abs/1912.12833): the minimum distance is approximated by the minimum of \((q^n-1)/(q-1)\) independent \(\mathrm{Binomial}(m,1-1/q)\) variables in the proportional regime, with its lattice extreme-value behavior. Targeted primary and own-branch/Cinna searches are separate from the historic scope; no claim about asymptotics in the \(s\ge1\) regime is included here.
