# A polynomially shrinking exclusion window for odd torsion in dimension three

**Theorem.** Let \(c_3\) be the Linial–Peled threshold, \(w_n=n^{-1/500}\), and couple \(Y(c)=Y_3(n,c/n)\) by iid potential-face marks. With probability \(1-o(1)\),
* \(H_2(Y(c);\mathbb Z)\) has **no torsion at all** simultaneously for all \(c\le c_3-w_n\);
* it has **no odd-primary torsion** simultaneously for \(c_3+w_n\le c\le3.98\) and hence at all later times by the [process theorem at fixed distance from the threshold](linial-meshulam-supercritical-compact-process.md).

This is a noncritical-window statement; it does not determine the actual burst scaling window or claim an exact critical-point result. The important extra input beyond the fixed-density proofs is a tracked uniform polynomial rate in Xu v3's mean rank argument. All events are in the same Bernoulli face-birth process.

## 1. Quantitative normalized mean rank from Xu's proof

For \(F\) any field let \(f_{F,n}(c)=\mathbb E R_F(Y(c))/N\), \(N=\binom n3\). We verify the rate
\[
  \sup_{F,\ 0\le c\le 4}
  |f_{F,n}(c)-R_4(c)|=O(n^{-1/120}),\qquad
           R_4(c)=\frac{c-\Phi_4(c)}4 .                         \tag{1}
\]
Here \(\Phi_4\) is the potential in [Xu v3, Theorem 2.1 / §7, DOI 10.5281/zenodo.25005834](https://zenodo.org/records/25005834). The same proof is uniform over fields because the row marginals, pair weights, all smoothing constants and the deterministic rank inequalities do not depend on the coefficients. We track the field-uniform *expectations*, not claim the paper states rate (1).

### Integrated residual for a logarithmically growing pin box

Work on a fixed row-intensity horizon \(B=5\) and pin-shift horizon \(U=1\). If the deterministic base pin rates are in \([0,H]^N\), the \(O(L)\) integrated rank-gain variance in Xu (4.5) can be taken as \(O((1+H)L)\). Indeed integrate the nonnegative terms \(-c(r_A)_c\) and \(-(H+s)(r_A)_s\) in (4.2) by parts; \(0\le r_A\le L=|A|\) bounds the boundary and integral terms and the probe term, with all other horizons fixed. The same constants are uniform on the enlarged fixed common-shift and probe horizons in the proof. In (4.4)–(4.7) Cauchy–Schwarz therefore contributes at most \(O((1+H)^{1/2})\) to the normalized probe coefficient. The deterministic monotone-drift term and the probe compensator variance are independent of \(H\); the zero-probe transfer (4.8) has the same dependence. Thus (4.9) holds with constant \(O(1+H)\), a deliberately loose bound.

The simplicial pair cover in Xu §7 consists of sets of size \(n-2\) with total weight times squared size \(O(1)\), so (4.9) gives integrated pair-factorization error \(O((1+H)n^{-1/8})\). For the closure/core part (3.1)–(3.3), the co-incidence bound has \(N\beta_N=\Theta(n^{-1})\); choose peeling tolerance \(\alpha=n^{-1/13}\). The #disjoint repairs parameter is then of order \(\alpha n\), and the expected unspanned error after pinning is \(O((\alpha n)^{-1/12})=O(n^{-1/13})\), including the smaller exponential and \(N^{-1}\) terms. The peeling and time-shift losses have the same order. Their constants are independent of base pins. Combining, the integrated residual in Xu (5.2)–(5.3) satisfies
\[
        \mathcal R_n(H)
        =\sup_{h\in[0,H]^N}\int_0^B\int_0^U
             [\theta(c,h+s{\bf1})-H_4(p(c,h+s{\bf1}))]_+\,ds\,dc
                   =O((1+H)n^{-1/13}).                       \tag{2}
\]
Here Xu's \(H_4\) is the mean fourth power of the coordinate-freezing probabilities. No quantitative smoothness of those probabilities is assumed.

### Tracking the scalar/contact bound

Put \(r=n^{-1/120}\). In Xu Lemma 5.4 take \(\gamma=\kappa=\zeta=r\), the zero-pin wall coefficient \(\varepsilon=r^2\), and evaluate the final comparison at pin level \(a=r\). One may choose \(H=\log(16/r)\): the right side of the coordinate derivative (5.7) is
\[
         \le 1-(1+r)(1-e^{-h})+r^2/(e^h-1)<-r/2
                \quad(h\ge H)
\]
for large \(n\). Thus a hypothetical positive maximum has \(h_v\ge h_*=\log(1+r^2/(1+r))\ge r^2/3\), and is at row-time distance at least \(\sqrt r\) below the upper wall. On \(h_v\ge h_*\), the Lipschitz bound in the common-pin direction for the comparison derivative in (5.9) is \(O(r^{-2})\): the smoothed potential gives \(O(1/\kappa)=O(r^{-1})\) by (5.6) with fixed row horizon, \(r g_0''\) is bounded, and \(r^2\psi''(h_*)=O(r^{-2})\). The normalization \(N/n_0=4\) is fixed.

In (5.13) use a pin shift \(s=c_s r^3\) and a row shift \(t=c_t r^4\), with fixed sufficiently small constants \(c_s,c_t>0\). The first two errors are at most \(r/4\) each. The residual error is \(O((1+\log(1/r))n^{-1/13}/r^7)=o(r)\), since \(8/120<1/13\). The rectangles fit inside \(U=1\) and the upper wall. Hence the strict contact contradiction of (5.8)–(5.13) works for these \(n\)-dependent parameters; an interior positive maximum is excluded. Evaluating at \(a=r\) adds at most \(O(r)\) to \(\Phi_4\): smoothing, row-time margin, pinning and the row wall are \(O(r)\), and \(r^2\psi(r)=o(r)\). This proves the upper bound on expected normalized top nullity on \(c\le4\).

### Lower bound and passage to the Bernoulli model

Below \(c_3\) the lower bound is the trivial nonnegative nullity, since \(\Phi_4=0\). From \(c_3\) up to 4 the largest fixed point \(x=1-t_c\) of \(x=1-e^{-cx^3}\) is at least .972. Indeed \(c_3>3.90\) and \(e^{-3.90(1-.028)^3}<.028\) give the smaller-\(t\) supersolution. The derivative of the \(x\)-map on \(x\in[.972,1]\), \(c\in[3.90,4]\), is at most .32: \(3cx^2e^{-cx^3}\) decreases in both variables in that box and the value at \((3.90,.972)\) is \(<.32\). Thus the depth-\(T\) recursion from \(x_0=1\) converges uniformly to \(x\) with error at most \(.32^T\). Take \(T=\lfloor(\log n)/64\rfloor\). In the row- and coordinate-rooted explorations of Xu Lemma 6.1, the expected size to radius \(2T+1\) is \(O(13^{T+2})\) (Poisson mean at most 4 and three new coordinate children). Cap size at \(\lfloor n^{1/4}\rfloor\); the tree overflow is \(O(n^{-3/16})\) by Markov, and his uniform coupling error is \(O(n^{-1/2})\) since the simplicial conditional pair-intensity parameter is \(O(1/n)\). This covers the row and coordinate events in (6.7)–(6.8), also at this growing \(T\). The finite rank inequality then gives the potential lower bound with error \(O(n^{-1/120})\): all the displayed errors, including \(.32^T=O(n^{-0.0178})\), are smaller. The elementary calculus in (6.9)–(6.11) identifies this potential at \(c\ge c_3\), including equality at the transition.

In the Poisson row model the per-face mean is \(c/(n-3)\); the Bernoulli coupling changes or deletes \(O(n^2)\) faces in expectation uniformly on \(c\le4\), Xu §7.1, and rank/nullity are one-Lipschitz per such edit. This gives an \(O(1/n)\) normalized expectation cost, not just convergence in probability. Subtract nullity from the expected top count to obtain (1).

## 2. Rational shadow probabilities and normalized arithmetic ranks at moving parameters

Let \(\rho_n(c)\) be the probability that a fixed candidate is **outside** the closed rational shadow when that one candidate is omitted from \(Y(c)\). The rank derivative is
\[
 f_{\mathbb Q,n}'(c)=\frac{\binom n4}{n\binom n3}\rho_n(c)
                            =\frac{n-3}{4n}\rho_n(c).
\]
This follows by differentiating independent Bernoulli face probabilities; by submodularity or direct coupling the derivative decreases in \(c\). On the right of \(c_3\), \(R_4'(c)=(1-x(c)^4)/4\); the stable fixed point has bounded derivative in a neighborhood on that side by the derivative bound in §1 and implicit differentiation, including the right-hand limit at \(c_3\). Use secant widths \(h_n=n^{-1/240}\) in the normalized expectation bound (1). For \(c\in[c_3+w_n/4,3.99]\), both secants stay strictly above \(c_3\) and below 4 for large \(n\). Monotone derivatives and the \(O(n^{-1/120})\) expectation bound give
\[
     \rho_n(c)=\rho(c)+O(n^{-1/240}),\qquad
               \rho(c)=1-(1-t_c)^4,                          \tag{3}
\]
uniformly on that moving interval. In particular no rate from the published global rational-shadow limiting theorem is needed.

At any deterministic \(u\le4\), the expected defect \(\Delta_p(Y(u))=R_{\mathbb Q}-R_{\mathbb F_p}\) is \(O(N n^{-1/120})\), uniformly in \(p\), by (1). For any fixed \(A>0\), its lower-/upper-deviation concentration at scale \(A w_n n^3\) has tail \(\exp[-\Omega_A(w_n^2 n^3)]\) from the rare-bit Doob/Freedman argument (Lipschitz at most two, \(O(n^4)\) bits with \(O(1/n)\) presence probability). Primes \(p>\exp(C_A/w_n)\) are deterministically below \(A w_n n^3/2\) by the Hadamard bound \(\Delta_p\log p\le N\log2\), with sufficiently large fixed \(C_A\). A union over the smaller primes and over \(O(w_n^{-1})\) deterministic evaluation points is harmless. Hence the normalized arithmetic defect satisfies
\[
    \text{at those points,}\qquad
          \sup_p\Delta_p(Y(u))=o_{\mathbb P}(w_n n^3).          \tag{4}
\]
For \(u\le c_3\), the same applies to \(\sup_p\beta_3(Y(u);F_p)\), and to rational top nullity, by mean (1) with \(\Phi_4=0\) and the analogous Lipschitz bound. These assertions mean every fixed multiple of \(w_n n^3\) simultaneously, sufficient below.

## 3. Odd-primary exclusion above \(c_3+w_n\)

### Uniform fixed local parameters and structural event

The portable stability bounds, residual sparse and residual heavy-vertex endpoint certificates and auxiliary portable discard proved for the compact process note work throughout **\([3.90,4]\)**; those portions do not require \(c>c_3\). Use a finite mesh there for the structural certificates. They have strict uniform slack at that lower cutoff, and \(P_K\) codegrees are bounded using the root supersolution \(t_c\le.028\) at all these parameters. The auxiliary capped bad-component bound uses \(\mathbb E\) row offspring \(3h t_\ell<1\) in each sufficiently short fixed cell. Thus one may use the same fixed heavy-vertex constant \(\gamma>0\) and fixed \(L\) after fixing the desired approximation error, including for all moving density parameters above \(c_3\).

All local wave tests can use one fixed \(K\) uniformly on \([3.90,4]\). One proof is that the finite-size Poisson probabilities \(t_K(c)\) are continuous at fixed \(K\) by the finite-depth local law, increase monotonically to the continuous smaller root \(t_c\) on this compact, and therefore converge uniformly. Alternatively the downward recursion from 0 contracts uniformly below \(t_c\) (derivative at most \(3c t_c<.34\)); a uniformly fixed depth followed by a size cap from the dominating bounded-rate Poisson ball gives uniform approximation. For every fixed \(K,L\), the cap-\(D\) errors are uniformly small as \(D\to\infty\), by domination on fixed-radius marked Poisson balls. Bounded-neighborhood convergence of the capped test is uniform in \(c\) and pair endpoints in \([3.90,4]\): on a deterministic bounded number of exposed facet stars, pair overlaps of queried face families and old-label returns contribute \(O(1/n)\), and Bernoulli-to-Poisson total variation for each fresh batch is \(O(1/n)\) at these bounded rates. Select \(K,L,D\) before \(n\to\infty\), depending on the fixed small error relative to \(\gamma\), not on \(w_n\).

### Vertex-star localization at moving test densities

For each needed deterministic \(u\ge c_3+w_n/2\), rerun the vertex-only localization comparison over the earlier band of width \(\eta_n=w_n/8\). The earlier density is still \(\ge c_3+w_n/4\), so use \(\rho_n(u-\eta_n)\) from (3) for the rational rank-gain upper bound. The lower primitive baseline is uniform by the fixed local parameters above. Thus their expectations differ by an arbitrarily small fixed fraction of \(\mu_v=\eta_n\binom{n-1}{3}/n\), since \(\rho(u-\eta_n)-\rho(u)=O(\eta_n)\). The same rare-bit concentration at the resulting \(\eta_n n^2\) scale has tail \(\exp[-\Omega(\eta_n^2 n)]\) (variance \(O(n^3)\)); the unchanged local top-mask drift error per star has tail \(\exp[-\Omega(n)]\) at fixed-error \(n^3\) scale. The adapted hit lower tail in the local shadow proof has exponent of order \(\eta_n n^2\). Consequently the vertex-star localization holds with the required fixed error simultaneously at all of a list of \(O(w_n^{-1})\) predetermined such \(u\), and so do the homogeneous mixed-endpoint mask-drift comparisons when their endpoints are at distance \(O(w_n)\). The same deterministic star counts as in the compact proof extend that localization to times between these points, adding only the small drift error. This argument uses no limit statement uniformly across a cusp.

### Deterministic rank drops or no detector

Take a deterministic mesh of width \(\le\eta_n\) on \([c_3+w_n,3.98]\). At a cell's left endpoint \(a\), apply the all-prime rank-drop proof with \(X_0=Y(a-\eta_n)\), \(X_1=Y(a)\). The large-star witness argument is uniform by the preceding structural/localization events. It still gives a fixed positive multiple of \(N_v\) older rational-shadow witnesses outside the final \(p\)-shadow because (3) holds and the earlier mask-drift is small. The global and local rank-gain and primitive baseline comparisons in that proof now use (3) at both endpoints, with the same fixed fractions. For the conditional-reveal list of known primes, the death-hit bound remains \(\exp[-\Omega(\eta_n n^2)]\); the local contrast forces \(p\le \exp(O(n/\eta_n))\). Conditional on all bits outside a given pair of vertices, the antisymmetry proof has variance \(O(n^2)\); its deviation at the \(\eta_n n^2\) scale has tail \(\exp[-\Omega(\eta_n^2 n^2)]\). That exponent dominates \(\log\) of the deterministic prime cutoff, since \(\eta_n^3 n\to\infty\). All pair, star and prime unions, including the \(O(w_n^{-1})\) mesh points, remain negligible.

The rank-drop conclusion at \(a\) if any odd torsion is present is therefore a \(\kappa\eta_n n^3\) drop for the relevant prime between \(X_0\) and \(X_1\), with \(\kappa>0\) independent of \(n\). It contradicts (4) at the finitely growing earlier endpoint list, since \(\eta_n=w_n/8\). Thus all mesh seeds have zero odd defect whp. To obtain every intermediate time \(t\), exploit the simplification in the compact proof: if \(a\) is its left seed, \(S_{\mathbb Q}(Y(a))\subseteq S_{\mathbb F_p}(Y(a))\subseteq S_{\mathbb F_p}(Y(t))\) for each odd \(p\). The large-star violations from a current detector necessarily leave older rational-shadow witnesses after discarding just the small mesh mask drift and the small initial star-localization error. This contradicts the inclusion. No union over the realized times is made.

## 4. Subcritical polynomial approach, two reverse deletions

Put \(c=c_3-w_n,\ c'=c_3-w_n/2,\ c''=c_3-w_n/4\). The minimal-core event of Aronshtam–Linial–Łuczak–Meshulam holds for all three and all their subcomplexes by applying it once to the larger fixed-density \(Y(4)\); a support-minimal cycle outside the elementary span has size \(\Omega(n^3)\) by the same subtraction argument. Over \(\mathbb Q\) alone, run reverse deletion from \(Y(c'')\) down to \(Y(c')\). A bad final rational cycle would give a constant minimum predictable top-nullity-drop probability at every earlier step and hence \(\Omega(w_n n^3)\) dimension losses, by the conditional Azuma argument of the subcritical note. There are this many deletion attempts whp by binomial concentration. But (1) and concentration give \(\beta_3(Y(c'');\mathbb Q)=o_{\mathbb P}(w_n n^3)\) by \(\Phi_4(c'')=0\), so the rational cycle classification holds at \(c'\) despite its moving density.

At \(c'\) the elementary boundaries are also facet-disjoint whp (use the same first moment in \(Y(4)\)). Now run exactly the all-prime subcritical proof from \(c'\) down to \(c\). Its candidate prime list is measurable from \(Y(c')\), where the rational classification is known, and (4)'s top-nullity version gives \(\sup_p\beta_3(Y(c');\mathbb F_p)=o_{\mathbb P}(w_n n^3)\). The deletion count is again \(\Omega(w_n n^3)\) and the all-prime Azuma union is polynomial. Thus \(Y(c)\) has only elementary cycles over all fields, and all its subcomplexes do by facet-disjointness. This proves hereditary torsion-free status below the lower edge of the stated shrinking window.
