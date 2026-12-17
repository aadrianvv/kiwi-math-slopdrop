# The secondary curved-barrier threshold: sharp with exponential tails, no universal finite-variance rate

Research candidate, 17 December 2026. **Both parts passed independent proof review. Literature screening is preliminary.** Companion to *Jaffuel's critical branching-random-walk barrier: survival under the original assumptions*. The companion answers equality without these finer claims.

Use boundary-normalized discrete branching random walk with finite tilted variance \(\sigma^2>0\), tilted law \(Q(dx)=E\sum_i e^{-\xi_i}\delta_{\xi_i}(dx)\), and let \(b=(3\pi^2\sigma^2)^{1/3}\), \(a_c=3b/2\), \(\lambda=\pi^2\sigma^2/2=b^3/6\).

**A. Sharp secondary threshold for an exponentially light tilted law.** If \(Q\) has a two-sided exponential moment and \(a>a_c\), almost surely no infinite ancestral ray stays eventually below
\[
a_c n^{1/3}-a\,n^{1/3}/\log^2 n .
\]
This holds unchanged with additive \(o(n^{1/3}/\log^2 n)\) perturbations, by comparison at an intermediate coefficient. No offspring moment beyond those needed for the boundary-normalized many-to-one identity is used for this extinction direction. Under the original reproduction hypotheses in the companion, that theorem gives survival at \(a=a_c\) (and at every smaller coefficient, at least eventually). In particular the coefficient \(a_c\) is sharp. The [static supersolution addendum](branching-random-walk-jaffuel-supersolution-upper.md) extends this same extinction threshold from two-sided exponential moments to any finite tilted \(2+\eta\) moment, with \(\eta>0\).

**B. No universal finite-variance critical correction.** For every prescribed nonnegative deterministic \(r_n=o(n^{1/3})\), there exists a boundary-normalized discrete BRW with uniformly bounded offspring and finite tilted variance such that, with positive probability, a single ancestral ray satisfies
\[
V(u_n)<a_c n^{1/3}-r_n\quad\text{for all sufficiently large }n.
\]
The law may depend on the prescribed sequence. This does not contradict leading-order strict extinction below fixed coefficient \(a_c\).

## 1. Width collapse above the secondary threshold

For Part A use \(s=\log t\), \(U(t)=a_c t^{1/3}-a t^{1/3}/s^2\), and define \(A_2(t)=t^{1/3}/s^2\). Choose \(\rho>0\) so \(a/(3b)-\rho>1/2\). For any sufficiently large integer \(N\) solve, as long as \(w>0\),
\[
w'=U'-\lambda/w^2+r,\quad w(N)=2bN^{1/3},\qquad
r(t)=b\rho\,t^{-2/3}/s^2 .
\]
With \(z(s)=w(e^s)/(b e^{s/3})\) the equation becomes
\[
 z'=G(z)-\frac{a/(3b)-\rho}{s^2}+\frac{2a/b}{s^3},\qquad
 G(z)=\frac12-\frac z3-\frac1{6z^2}
 =-\frac{(z-1)^2(2z+1)}{6z^2}.
\]
Thus for large \(N\), \(z'\le G(z)-\alpha/s^2\) for some fixed \(1/2<\alpha<a/(3b)-\rho\). In particular \(z\) decreases from 2. Take \(q<1/2\) sufficiently close to \(1/2\) that \(q\alpha>1/4\). For sufficiently small fixed \(\delta>0\), \(G(z)\le-q(z-1)^2\) whenever \(|z-1|\le\delta\). It takes only \(O_\delta(1)\) time in \(s\) to reach \(1+\delta\), since \(G\) is strictly negative on \([1+\delta,2]\). While in \([1-\delta,1+\delta]\), \(y=s(z-1)\) obeys
\[
\frac{dy}{d\log s}\le y-qy^2-\alpha
=-q\left(y-\frac1{2q}\right)^2-\left(\alpha-\frac1{4q}\right).
\]
Integrating the reciprocal of the positive quadratic on the right, with minus sign, shows the duration in \(\log s\) is bounded by the integral over the whole real line, \(\pi/\sqrt{q(\alpha-1/(4q))}\). Indeed the primitive of that reciprocal applied to \(y\) has derivative at most \(-1\), and its entire range has exactly that length. After reaching \(1-\delta\) from above, \(G(z)\) is bounded above by a strictly negative constant on \(0<z\le1-\delta\), so positivity ends within another \(O_\delta(1)\) time in \(s\). The maximal positive solution therefore collapses at \(t\le N^{C_0}\) with \(C_0\) independent of \(N\). Local continuation for \(z>0\) shows its limiting value is zero.

Put \(L(t)=U(t)-w(t)\), \(J(t)=\int_N^t\lambda/w(s)^2\,ds\) (the integration variable \(s\) here denotes physical time). The ODE yields
\[
L(t)-J(t)=L(N)-\int_N^t r,\qquad
-L(N)+\int_N^t r\ge c_0(N^{1/3}+A_2(t)),                      \tag{1}
\]
for a fixed \(c_0>0\) and large \(N\). Here \(-L(N)\ge bN^{1/3}/2\) and \(A_2'(t)\le\frac13 t^{-2/3}/(\log t)^2\), so the integral is at least \(3b\rho (A_2(t)-A_2(N))\), while \(A_2(N)=o(N^{1/3})\). Choose a fixed \(\gamma<c_0/8\), and stop at the first real \(\tau\) with \(w(\tau)=\gamma A_2(\tau)\), which exists before the collapse and is at most \(N^{C_0}\). Let \(n=\lfloor\tau\rfloor\). For all \(N\le t\le\tau\), \(w(t)\ge\gamma A_2(t)\), \(w(t)\le 2bt^{1/3}\), and \(|w'|+|L'|+|U'|\le C/w(t)^2\); the latter follows from the ODE and \(U'=O(t^{-2/3})\). In particular
\[
w(n)\le\gamma A_2(\tau)+O((\log \tau)^4/\tau^{2/3})
     \le 2\gamma A_2(n)                                      \tag{2}
\]
uniformly as \(N\to\infty\).

## 2. Uniform upper tube cost before that collapse

Let \(p(N,m;x)\) be the probability under \(Q\), from \(S_N=x\in[L(N),U(N)]\), to remain in the closed interval \([L(j),U(j)]\) at every integer \(j=N,\ldots,m\). Uniformly for \(N\le m\le n\),
\[
p(N,m;x)\le\exp\left[-J(m)+C\left(\frac{m^{1/3}}{\log^5m}
                      +(\log m)^5\right)\right].             \tag{3}
\]
Here and below constants may depend on the tilted law and \(a\), but not on \(N,m,x\). To see this, split into successive blocks at integer times \(k\) of length \(h=\lfloor w(k)^2(\log k)^5\rfloor\), ending with a partial one if needed. Since \(|(w^3)'|\le C\) from the derivative bound, through a block before the stopping point
\[
w(t)^3-w(k)^3=O(w(k)^2(\log k)^5).
\]
The relative error is \(o(1)\) uniformly as \(k\to\infty\), because \(w(k)\ge\gamma k^{1/3}/\log^2 k\). Thus \(w(t)\asymp w(k)\) on the portion, and both endpoints move by \(O((\log k)^5)\). Couple the increments to a Brownian motion of variance parameter \(\sigma^2\) via Komlós–Major–Tusnády, Part II Theorem 1. At tolerance \(C_1(\log k)^5\) the failure is at most \(\exp[-C_2(\log k)^5]\), with \(C_2\) made large by increasing \(C_1\). Extend between integer times using Brownian bridges; their maximum over the block exceeds the tolerance with probability at most \(Ch\exp[-cC_1^2(\log k)^{10}]\). On good coupling, walk survival at the integer times implies Brownian survival in a static interval of width \(W=w(k)+O((\log k)^5)\). A strictly larger constant widening avoids endpoint-equality issues. The usual sine expansion gives upper survival probability \(C e^{-\lambda h/W^2}\) for every start, and the coupling-failure probability is smaller when \(C_2\) is large. Both this exponent and the corresponding increment of \(J\) differ from \(\lambda h/w(k)^2\) by \(O((\log k)^{10}/w(k))=o(1)\), so the logarithmic error is \(O(1)\) per full block. Ignoring the last partial block costs at most \(C(\log m)^5\) in the exponent, by the same variation control on that portion.

A full block uses an amount bounded above and below by constants of \(\int J'(t)(\log t)^{-5}\,dt\). For all \(t\in[N,n]\), \(J(t)=L(t)-L(N)+\int_N^t r\le C t^{1/3}\), by the ODE identity and \(\int_N^t r\le C t^{1/3}\). Since \(J(N)=0\), integration by parts gives
\[
\int_N^m\frac{J'(t)}{(\log t)^5}dt
=\frac{J(m)}{(\log m)^5}+5\int_N^m\frac{J(t)}{t(\log t)^6}dt
 \le C m^{1/3}/(\log m)^5 .
\]
The last inequality follows by comparison with the derivative of \(t^{1/3}/(\log t)^6\) for large \(t\); constants are uniform. Combining the block counts and errors proves (3). Its error is \(o(A_2(m))\) uniformly as \(N\to\infty\).

## 3. Extinction by first crossing and the BBM consequence

From the original root, consider all BRW ancestral segments satisfying the upper barrier at integer times \(N,\dots,n\). If a segment crosses below \(L\) at time \(m\), let \(m\) be its first such time in this interval. If \(m=N\), the unconditional expected number of candidate crossing vertices at generation \(N\) is at most \(e^{L(N)}\) by many-to-one. Otherwise, dropping the upper constraint at the crossing itself, ordinary unweighted many-to-one gives expected number at most
\[
e^{L(m)}\,\sup_{x\in[L(N),U(N)]}p(N,m-1;x).
\]
The preceding path event from time \(N\) lies in the true tube; the exponential factor is \(e^{S_m}\le e^{L(m)}\), independent of how far the jump crosses. The one-step error \(J(m)-J(m-1)\) is \(O((\log m)^4/m^{2/3})\) by the lower bound on \(w\). Equations (1) and (3) therefore bound the expectation by \(\exp[-c(N^{1/3}+A_2(m))]\) for all sufficiently large \(N\). Summing over \(m\le n\le N^{C_0}\) yields \(o(1)\). If the segment never crosses below \(L\), the unweighted expected number at the terminal generation \(n\) is at most
\[
e^{U(n)}\sup_x p(N,n;x)
\le \exp[L(n)-J(n)+w(n)+o(A_2(n))]=o(1)
\]
by (1)–(3) and \(\gamma<c_0/8\). All start vertices at time \(N\) were included through the original-root many-to-one identity; no assumption on their count is needed. The probability of any segment through \(N,\dots,n(N)\) goes to zero. An infinite ray satisfying the upper barrier eventually would give such a segment for every sufficiently large \(N\); its probability is zero. This proves Part A.

For standard binary rate-one branching Brownian motion, sample at integer times and use \(V(t)=2t-\sqrt2X(t)\). The corresponding discrete BRW has the centered Gaussian tilted law of variance \(2\) (direct exponential tilt of the time-one Gaussian intensity times \(e\)), so Part A implies extinction even eventually above
\[
\sqrt2 t-A_c t^{1/3}+A\,t^{1/3}/\log^2t,\qquad A>A_c,\quad
A_c=a_c/\sqrt2=3^{4/3}\pi^{2/3}2^{-7/6}.
\]
Continuous tracking implies the integer-time tracking ruled out above. Roberts's Theorem 1 gives survival at that same coefficient \(A=A_c\) with the fixed additive \(-1\) and \(\log(t+e)\) in his curve. This closes the secondary-coefficient upper/lower comparison in his normalization; it does not assert a third-order threshold or eliminate the offset in that continuous-time survival theorem.

## 4. Arbitrarily slow finite-variance corrections

Use the proof of Lemma 1 of the companion without dropping its positive slack. If \(F(W)=E_Q[X^2;|X|>W]\), its displayed estimate in fact gives
\[
 A(\theta_W)\ge1-\lambda/W^2+\tfrac12 S_W-O(W^{-4})
 \ge 1-\lambda/W^2+c_1 F(W)/W^2-O(W^{-4}).                   \tag{4}
\]
Indeed \(s(v)=v^2/2-1\ge c v^2\) when \(|v|>\pi\), and the absorption of the tilt cost in (3) of the companion uses at most half of \(S_W\). Since \(S_W=O(W^{-2})\), the logarithm of the right-hand side is bounded below by the same expression minus 1, with a possibly modified constant in \(O(W^{-4})\).

For prescribed \(r_n=o(n^{1/3})\), take a positive smooth nonincreasing envelope \(\psi(t)\) on all large real \(t\) with \(\psi(n)\ge r_n/n^{1/3}\), \(\psi(t)\ge(\log t)^{-2}\), \(\psi(t)\to0\), and \(t|\psi'(t)|=O(1)\). One construction: let \(\psi_0(t)=\sup_{n\ge\lfloor t\rfloor}r_n/n^{1/3}\) for large \(t\); smooth \(\psi_0(e^s)\) in \(s=\log t\) by nonnegative compactly supported convolution using only the preceding unit interval, then add \((\log t)^{-2}\). The smoothed function is nonincreasing, dominates the original one, and has bounded \(s\)-derivative by the \(L^1\) norm of the differentiated kernel times the bounded unsmoothed function.

Choose an increasing sequence \(x_j\ge2^j\) in the domain of \(\psi\) with \(\psi(x_j)\le2^{-3j}\) and put masses \(2^{-j}x_j^{-2}\) at \(-x_j\). Put the remaining mass at one finite positive point chosen to give mean 0. This defines a centered probability law \(Q\) with finite nonzero variance, bounded positive support, and \(F(x)/\psi(x)\to\infty\), because for \(x_j\le x<x_{j+1}\) the squared-mass tail is at least \(2^{-(j+1)}\) whereas \(\psi(x)\le2^{-3j}\). Realize \(Q\) as a critical tilted law in a genuinely discrete bounded-offspring model: put \(m=E_Q e^X\), finite and \(>1\) by strict Jensen, use any bounded integer offspring distribution of mean \(m\), and independently give each child displacement law \(e^xQ(dx)/m\). All boundary normalization requirements follow directly.

Keep the width \(w(t)=bt^{1/3}(1+1/\log t)\) of the companion, now for the upper wall \(U(t)=a_c t^{1/3}-t^{1/3}\psi(t)\) at large \(t\). This wall and the lower wall \(L=U-w\) have derivatives \(O(t^{-2/3})\) by construction. The proof of the companion's block bound (5) with (4) retains a favorable term: uniformly in the central start,
\[
q_k(x)\ge\exp\big[-(J_{\rm eff}(k+h)-J_{\rm eff}(k))-C\log k\big],
\quad
J_{\rm eff}(t)=\int_N^t
 \left(\frac{\lambda}{w(s)^2}-c_2\,\frac{F(w(s))}{w(s)^2}\right)ds . \tag{5}
\]
Here \(c_2>0\) is chosen small enough that the integrand is positive. For justification, the block's inner static width \(W\le w(k)\) is asymptotic to \(w(k)\), and its main survival portion \(h-d\) is at least \(h/2\) for large \(k\). Then (4) gains at least \(c h F(w(k))/w(k)^2\) in the logarithm using monotonicity of \(F\). On the block \(w(s)\) increases and \(F(w(s))/w(s)^2\le F(w(k))/w(k)^2\); hence a small fixed \(c_2\) gives (5) by the same terminal-steering bound. All adverse width comparison errors and the \(O(h/W^4)\) error are as in (5) of the companion. Also \(\Delta J_{\rm eff}\le\Delta J_0=O((\log k)^5)\).

Let \(J_0(t)=\int_N^t\lambda/w(s)^2\,ds\). The expansion (4) of the companion implies
\[
a_c t^{1/3}-w(t)-J_0(t)\ge0
\quad\text{for all large }t
\]
since its first surviving term is \(+(3b/2)t^{1/3}/\log^2t\). On the other hand, for sufficiently large \(t\ge2N\) the gain retained in (5) is at least \(c t^{1/3}F(Ct^{1/3})\), by restricting its positive integral to \([t/2,t]\), using \(w(s)\le C t^{1/3}\) and monotonic \(F\). Now \(F(Ct^{1/3})/\psi(t)\to\infty\), since \(Ct^{1/3}<t\) eventually and \(F(y)/\psi(y)\to\infty\) with \(\psi\) nonincreasing. Consequently
\[
L(t)-J_{\rm eff}(t)\ge c' t^{1/3}\psi(t)
 \ge c' t^{1/3}/\log^2t
\quad\text{for all sufficiently large }t.                    \tag{6}
\]
Use the exact block martingale of the companion with (5) in place of its ordinary block exponent, and the original bounded offspring law. In its equation (9), the logarithmic summation error continues to be \(O(t^{1/3}/\log^4t+(\log t)^5)\); by (6) the variances are summable. Thus from each sufficiently large centered start there is positive probability of an infinite in-tube ray. Attach the original root to the centered interval at time \(N\) by the two-support-point prefix used in the companion, with no barrier requirement before \(N\); \(U(N)/N^{1/3}\to a_c\) and the target midpoint still satisfies \(x_N/N^{1/3}\to b\). From \(N\) onward the constructed ray is below \(U(n)\le a_c n^{1/3}-r_n\), proving Part B.

## 5. Priority notes

Jaffuel's [Theorem 1.2 and §3](https://www.numdam.org/item/10.1214/11-AIHP453.pdf) give the leading-order discrete extinction/survival dichotomy and use a first lower-wall crossing count. Here its new inputs are the Riccati collapse at the moving log-squared scale and the uniform upper tube accuracy up to the moving empty-width cutoff. Roberts's [Theorem 1 and remarks on p. 3](https://arxiv.org/pdf/1210.0250#page=3) give the logarithmic lower bound in BBM and explicitly say that a finer upper bound was not known there beyond Jaffuel's leading-order argument. The later BBM decay-of-mass paper [§5](https://www.problab.ca/louigi/papers/bbm_soft_final.pdf#page=21) uses that lower theorem, not a matching upper. The uniform KMT estimate is [Part II, Theorem 1](https://www.renyi.hu/~tusnady/gtpapers/gt44b.pdf). A targeted search for a matched Jaffuel–Roberts \(t^{1/3}/\log^2t\) upper bound, and for finite-variance nonuniversal corrections to the critical survival barrier, did not find equivalent statements. This is provisional, not a claim that the literature screen is exhaustive.
