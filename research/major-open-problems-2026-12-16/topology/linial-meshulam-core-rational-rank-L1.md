# First expected top Betti correction by upgrading the realized core-rank law to \(L^1\)

**Corollary (d2,d3).** Fix \(d\in\{2,3\}\) and \(c>c_d\). The realized rational core-rank correction of [the rank-correction note](linial-meshulam-core-rational-rank-correction.md) holds in \(L^1\) after its \(n^{d-1}\) normalization. Consequently for fixed \(c\ge30\), where the actual expected core-surplus expansion of [the core-surplus note](linial-meshulam-core-surplus-actual-expansion.md) applies, the first **absolute expected Betti** correction is
\[
 \mathbb E\beta_d(Y_d(n,c/n);\mathbb Q)
 = \frac{n^d}{d!}\left[\frac{c}{d+1}(1-t_c)^{d+1}
                   +ct_c(1-t_c)^d-(1-t_c)\right]
   + n^{d-1}\left[\mathcal K_d(c)+\frac{1}{(d-1)!}
       +\frac{-\log(1-z)-z-z^2/2}{2(d-1)!}\right]
   +o(n^{d-1}),
 \qquad z=c t_c(1-t_c)^{d-1}.
\]
Here \(\mathcal K_d(c)\) is exactly the convergent expected actual-core surplus series of that theorem, not its one-round proxy. The \(L^1\) statement for the **relative realized** correction holds at all fixed supercritical densities in these two dimensions, but the **absolute expected** formula uses the high-density expectation theorem. No new moving-window or fluctuation claim.

## Proof of uniform integrability

With notation from the realized rank correction, put \(X_n=n^{-(d-1)}\dim(Q_C/B_C)\ge0\). Its convergence in probability to the balanced seed intensity is already proved. The high-good event of the rational-local-cohomology theorem has failure \(O(n^{-B})\) for any prescribed fixed \(B\), by choosing the logarithmic support cutoff sufficiently large. On its complement \(X_n\le \binom nd/n^{d-1}=O(n)\), so its expected contribution is negligible. This event is the *original small-generator event*, not the weaker event of successful finite-site validations.

For a fixed \(M\), on that event decompose the spanning original cocycles as follows. Portable waves restrict to zero on the core. Exceptional support sizes above \(M\), and subleading supports of all sizes, contribute at most \(R_{M,n}\) normalized dimensions, where the marked original support counts give
\[
            \limsup_n \mathbb E R_{M,n}
                      \ \le C\sum_{s>M}\operatorname{poly}(s)\rho^s,
                      \qquad \rho<1.
\]
Indeed each minimum rational support has one-dimensional kernel, and subleading supports contribute only \(O(n^{d-2})\) before normalization. These are unconditional upper bounds on the **number of certificates**, not claims about the dependence of selected local neighborhoods.

All remaining bounded leading pieces contribute at most one dimension per present **naked** seed: the attached pair trees peel and the private cycle form is unique up to scale. This particular upper estimate does not require public validation, core membership of the seed, disjoint supports, or omitting any conflict. Write \(G_{M,n}\) for the number of present naked seeds in this finite type list, ignoring all protection. Then on the high-good event
\[
                  X_n\le G_{M,n}/n^{d-1}+ R_{M,n}.
\]
For each fixed \(M\), \(\mathbb E[(G_{M,n}/n^{d-1})^2]\) is bounded. Indeed disjoint pairs are of order \(n^{2(d-1)}\) in expectation; if a pair shares \(k\) labels and \(j>0\) prescribed tops, a proper common subfamily has \(k\ge j+d\) by strict seed tightness, and a full containment of a distinct smaller seed is impossible by the same strictness. If \(j=0\) any label overlap only decreases the exponent. The identical pair terms are \(O(n^{d-1})\). This bounded second moment concerns naked seeds only; it does not assert such a bound for arbitrary exceptional support counts.

For \(\lambda>0\) use \((X_n-\lambda)_+\le (G_{M,n}/n^{d-1}-\lambda)_++R_{M,n}\) on the good event, and the negligible expected failure contribution elsewhere. First for fixed \(M\) send \(\lambda\to\infty\) using its bounded second moments, then \(M\to\infty\) using the exponential tail. This gives
\[
                     \lim_{\lambda\to\infty}\limsup_n
                          \mathbb E[(X_n-\lambda)_+]=0 .
\]
Equivalently the \(X_n\) are asymptotically uniformly integrable (for example \(X_n{\bf1}_{X_n>2\lambda}\le2(X_n-\lambda)_+\)). Thus convergence in probability gives convergence in \(L^1\) to the same constant. Separately \(|\dim B_C-\binom{n-1}{d-1}|/n^{d-1}\) is deterministically bounded and converges to zero in probability, hence also in \(L^1\).

Finally the exact identity \(\beta_d=|F_C|-|R_C|+\dim B_C+\dim(Q_C/B_C)\) holds under the actual degree-one peeling. Take expectations in it and use the known expectation of \(|F_C|-|R_C|\) and \(\binom{n-1}{d-1}=n^{d-1}/(d-1)!+O(n^{d-2})\). This proves the claimed formula without upgrading any of the probabilistic validation errors directly to a moment bound.