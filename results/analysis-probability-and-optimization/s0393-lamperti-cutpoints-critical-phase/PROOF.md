# The critical cutpoint phase transition for bounded-jump Lamperti processes

**Research draft; 19 December 2026.** [Lo–Menshikov–Wade, *Cutpoints of non-homogeneous random walks*, ALEA 19 (2022), 493–510, Problem 1.6, printed p. 497](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=5) ask for the Csáki–Földes–Révész critical-window cutpoint phase transition in their more general setting. They quote the nearest-neighbor family \(2x\mu_1(x)=1+(\log\log x)^{-\beta}\), \(\mu_2(x)=1\), where the boundary is \(\beta=1\). Their Theorem 1.2 assumes a positive constant lower Lamperti margin, and their Theorem 1.3 gives finiteness for an upper margin of order \(1/\log x\). Neither covers the log-log window. We give its boundary under their corresponding adapted/Markov hypotheses, and an integral criterion for a broader class of critical profiles.

Let \(X_n\ge0\) be adapted to \(\mathcal F_n\), with jumps of magnitude at most \(B\), nonconfinement \(\limsup X_n=\infty\) almost surely, and \(v_n=\mathbb E[(X_{n+1}-X_n)^2\mid\mathcal F_n]\ge v_0>0\) uniformly on sufficiently large \(X_n\). These are the contents of their (B), (N), (V) used below. Put \(m_n=\mathbb E[X_{n+1}-X_n\mid\mathcal F_n]\). Let \(L\ge1\) be eventually nondecreasing and \(C^1\) with \(xL'(x)\to0\); take all conditions on \(L\) only for sufficiently large real \(x\). Write \(C\) and \(C_s\) for the ordinary and strong spatial cutpoint sets in their Definition 1.1: a cut time at site \(x\) has all past positions \(\le x\) and all future positions \(>x\); for strong the past inequality is strict. An \((h,k)\) cut interval has length at least \(h\) and at least \(k\) separate trajectory sites in its interior, all its visited interior sites being strong cutpoints.

**Theorem.** Suppose for fixed \(0<c_-\le c_+<\infty\), uniformly in \(n\) almost surely on sufficiently large \(X_n=x\),
\[
 \frac{c_-}{L(x)}\ \le\ \frac{2xm_n}{v_n}-1\ \le\ \frac{c_+}{L(x)}. \tag{1}
\]
* If \(\int^\infty dx/[x\log x\,L(x)]=\infty\), then almost surely there are infinitely many disjoint \((h,k)\) cut intervals for every fixed \(h>0,k\ge1\), hence infinitely many strong cutpoints. No Markov property is used.
* If \(\int^\infty dx/[x\log x\,L(x)]<\infty\), assume additionally their (M): time-homogeneous irreducibility on an unbounded uniformly locally finite half-line state space, with the uniform next-state paths of their (1.6). Then almost surely there are only finitely many ordinary cutpoints. For this direction one can replace the lower inequality in (1) by the weaker \(m_n\ge0\) eventually.

In particular \(L(x)=(\log\log x)^\beta\), \(\beta>0\), gives infinite strong cutpoints for \(0<\beta\le1\) and finite ordinary cutpoints for \(\beta>1\), throughout the respective original generality of the two one-dimensional theorems. This covers the actual normalized drift approximation in (1), not arbitrary asymptotically critical drifts. No assertion about nonspherical or spherical cut annuli under unrestricted anisotropy is made.

## 1. Scale barriers and stopped exits

Choose \(x_0\) sufficiently large and, for \(\theta>0\), put
\[
 S_\theta(x)=\exp\!\left(-\theta\int_{x_0}^x\frac{du}{uL(u)}\right),\quad
 f_\theta(x)=S_\theta(x)/x,\quad
 G_\theta(x)=\int_x^\infty f_\theta(u)\,du.
\]
We have \(L(x)=o(\log x)\) by integrating \(xL'(x)\to0\); thus \(S_\theta\) decays faster than any power of \(\log x\). In particular \(G_\theta\) is finite and \(L(x)S_\theta(x)\to0\). Since \((LS_\theta)'=S_\theta(L'-\theta/x)\sim-\theta f_\theta\), integration gives \(G_\theta(x)\sim L(x)S_\theta(x)/\theta\). Also
\[
 -G_\theta'(x)=f_\theta(x),\qquad
 G_\theta''(x)=\frac{f_\theta(x)}x(1+\theta/L(x)),\qquad
 |G_\theta'''(x)|\le C f_\theta(x)/x^2 .
\]
The third-derivative estimate holds uniformly within a fixed jump length of \(x\), by the logarithmic derivative of \(f_\theta\) and \(xL'(x)\to0\). Thus the bounded-jump Taylor expansion yields, on \(X_n=x\) large,
\[
 \mathbb E[G_\theta(X_{n+1})-G_\theta(x)\mid\mathcal F_n]
 =\frac{f_\theta(x)}{2x}
       \big[(1+\theta/L(x))v_n-2x m_n\big]+O(f_\theta(x)/x^2). \tag{2}
\]
As \(L=o(x)\) and \(v_n\ge v_0\), this gives a stopped submartingale for \(\theta>c_+\) and a stopped supermartingale for \(0<\theta<c_-\), while above a sufficiently high threshold. Values below the threshold can be extended boundedly; all exit locations in the following uses are within \(B\) of or above a large boundary.

Use \(\tau_{s,x}=\inf\{n\ge s:X_n\le x\}\) and \(\eta_{s,y}=\inf\{n\ge s:X_n\ge y\}\), with weak upper entrance. These formulas can be used after stopping times by conditioning on each integer value of the time. For \(x<X_s\le x+C_0\), with \(C_0<\infty\) fixed, the submartingale in (2) stopped at the two exits gives, uniformly,
\[
 \mathbb P(\eta_{s,y}<\tau_{s,x}\mid\mathcal F_s)
 \le \min\!\left\{1,\frac{C f_{\theta}(x)}
                         {\int_{x-B}^{y}f_{\theta}(u)\,du}\right\}
 \le \min\!\left\{1,\frac{C}{x\min(L(x),\log(y/x))}\right\}\quad(y>x). \tag{3}
\]
For \(y\le x+C_0\) take the constant large enough and use the trivial bound one. Otherwise, the first inequality follows by bounding the values at lower and upper exits by \(G_\theta(x-B)\) and \(G_\theta(y)\), respectively, and bounding the numerator \(G_\theta(x-B)-G_\theta(x+C_0)\) by \(C f_\theta(x)\). For the second, integrate just from \(x\) to \(y\wedge(xe^{L(x)})\). Nondecreasing \(L\) gives \(S_\theta(u)\ge e^{-\theta}S_\theta(x)\) on that interval, producing the indicated logarithm. Upper entrances are finite by nonconfinement. Let \(y\to\infty\) to get the upper escape bound \(C/[xL(x)]\).

For every fixed \(\delta>0\), the nonnegative supermartingale at \(\theta<c_-\), stopped at \(\tau_{s,x}\), gives on \(X_s\ge x+\delta\)
\[
 \mathbb P(\tau_{s,x}=\infty\mid\mathcal F_s)
 \ge 1-\frac{G_\theta(x+\delta)}{G_\theta(x)}
 \ge \frac{c_\delta}{xL(x)}. \tag{4}
\]
Indeed, stop first at the minimum of \(\tau_{s,x}\) and a deterministic cutoff; the return event contributes at least \(G_\theta(x)\), and let the cutoff grow. The final bound follows from the tail asymptotic and local slow variation over the fixed width \(\delta\). This direction uses the lower drift margin in (1); (3) and upper escape use only the upper margin.

## 2. Divergent half, including adapted processes

Fix \(h>0,k\ge1\). When \(x\) is large, nonnegative drift, the second moment bound and bounded increments give a uniformly positive conditional probability of an increment at least \(\varepsilon>0\) [as in Lo–Menshikov–Wade Lemma 4.1](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=7). Indeed \(\mathbb E[\Delta_+\mid\mathcal F_n]\ge v_0/(2B)\) since \(|\Delta|\ge\Delta^2/B\) and \(m_n\ge0\); choose \(\varepsilon<v_0/(2B)\) and use \(\Delta_+\le \varepsilon+B{\bf1}_{\Delta\ge\varepsilon}\).

Choose constants \(b_*>\max(h,(k+1)B)+1\) and an integer \(J\ge k\) with \(J\varepsilon>b_*+1\). Starting at any deterministic time \(s\), use spatial trial levels \(x\) in a fixed integer-spaced arithmetic progression, with spacing \(D_*> \max(b_*,(J+1)B+1)\), and only levels \(x>\max_{u\le s}X_u\) above a fixed deterministic cutoff. Let \(E_x\) be the event of \(J\) increments at least \(\varepsilon\) starting at the first entrance into \([x,\infty)\) after \(s\). This entrance is at a position in \([x,x+B]\), so on \(E_x\) the end of the prefix is in \([x+b_*+1,x+(J+1)B]\). Let \(A_x\) additionally require no return to \([0,x+b_*]\) after this prefix. All visits in the open interval \((x,x+b_*)\) take place during the strictly increasing prefix and are strong cutpoints, since the path before the entrance was \(<x\). At least its first \(k\) positive steps yield distinct interior visits. The fixed progression ensures disjoint intervals. By (3)–(4) and the uniform probability of the positive steps, conditionally on \(\mathcal F_s\),
\[
 c a_x\le \mathbb P(A_x\mid\mathcal F_s)\le C a_x,\qquad
 a_x=\frac1{xL(x)}. \tag{5}
\]
For \(y>x\) another eligible level, its first entrance is after the end of the \(x\)-prefix whenever \(E_x\) occurs, since the prefix cannot get as high as \(y\). On \(A_x\cap A_y\) the path from the end of the \(x\)-prefix until entrance at \(y\) has to avoid \([0,x+b_*]\). This prefix requirement is measurable by that entrance, whereas the conditional probability of the remaining \(A_y\) from its entrance is at most \(C a_y\) uniformly by the upper escape bound, even after conditioning on the prefix. Applying (3) after the \(x\)-prefix gives
\[
 \mathbb P(A_x\cap A_y\mid\mathcal F_s)\le C a_y K(x,y),\qquad
 K(x,y)=\min\!\left\{1,\frac{C}{x\min(L(x),\log(y/x))}\right\}. \tag{6}
\]
The boundary in (3) is actually \(x+b_*\), but changing it by this fixed amount and increasing \(C\) gives (6) on the stated spacing, since \(L\) is nondecreasing and \(\log(y/(x+b_*))\) is bounded below by a positive constant times \(\log(y/x)\) for \(y-x\ge D_*>b_*\).

Put \(H=\sum_x a_x/\log x\) over an eligible finite range of \(x\) from the starting threshold through a cutoff \(R\), and \(Z=\sum_x {\bf1}_{A_x}/\log x\). Conditionally on \(\mathcal F_s\), \(EZ\) is comparable to \(H\), and \(EZ^2\le C(H+H^2)\). To verify the latter bound, use (6) and sum over later levels first. When \(x<y\le2x\), \(K(x,y)\le C/(y-x)\), while \(a_y/\log y\le a_x/\log x\); the harmonic sum bounds this part by \(Ca_x\). When \(2x<y\le xe^{L(x)}\), we have \(K(x,y)\le C/[x\log(y/x)]\); monotonicity of \(L\) and the integral of \(1/[y\log(y/x)]\) bound this part by \(Ca_x[1+\log L(x)]/\log x\le C'a_x\). (If the intermediate interval is empty it contributes zero.) The remaining \(y\)'s have \(K(x,y)\le Ca_x\) and contribute at most \(Ca_xH\). Summing over \(x\) with \(1/\log x\), and including the diagonal, gives the claimed second moment bound. All constants are deterministic and uniform over the history; eligibility of each \(x\) is \(\mathcal F_s\)-measurable.

Divergence of the integral implies \(H\to\infty\) along this progression after any finite threshold, by monotone integral comparison. Conditional Paley–Zygmund therefore gives a fixed positive lower bound on \(\mathbb P(Z\ge\tfrac12 E[Z\mid\mathcal F_s]\mid\mathcal F_s)\) as \(R\to\infty\). For any fixed numerical target \(L_0\), the conditional expectation threshold eventually exceeds \(L_0\) almost surely, and the sums \(Z\) are nondecreasing. Sending first \(R\) and then \(L_0\) to infinity shows that the probability of infinitely many of the certified intervals, conditional on \(\mathcal F_s\), is at least this fixed positive bound for every \(s\). The event that there are infinitely many disjoint genuine \((h,k)\) intervals is defined for the whole trajectory and contains the certification event for each \(s\). Lévy's upward theorem now makes its probability one. Taking a countable intersection for integer \(h,k\) gives the assertion for all required \(h,k\).

## 3. Convergent half under (M)

For each large site \(y\ge X_0\), a cutpoint requires avoidance of \([0,y]\) after first crossing strictly above \(y\). The jump bound puts the overshoot at most \(B\) above \(y\), so (3) gives its conditional probability given \(X_0\) at most \(C/[yL(y)]\). Under uniform local finiteness, the expected cut count in the enlarged block \([x/2,2x]\) is thus \(O(1/L(x))\) for \(x>2X_0\): \(L(x/2)\sim L(x)\) follows from \(xL'(x)\to0\), and there are \(O(x)\) states in this block.

Apply the [strict-exit last-cut comparison proved in §1 of the weak-first-moment manuscript](lo-menshikov-wade-cutpoints-sharp-weak-first-moment.md), in the paragraph proving its (2a) and the ensuing harmonic lower bound. That comparison uses only (M), bounded jumps, the lower second moment and eventually nonnegative drift: for each possible rightmost cut \(r\in[x,2x]\) it conditions at the **first strict exit** above \(r\), which must jump from \(r\); the uniform expected number of pre-exit visits to \(r\) is bounded by (M). Its lower construction of earlier strong points uses exact first entrance to \(r\) followed by the same immediate exit jump, and therefore does not assume that there are no left excursions after the first visit to an ordinary cutpoint. It gives the enlarged-block expected count at least \(c\log x\) times the probability of any cutpoint in \([x,2x]\), conditional on \(X_0\). Coupling this lower bound with the preceding expectation upper gives
\[
 \mathbb P(C\cap[x,2x]\ne\varnothing\mid X_0)\le \frac{C'}{\log x\,L(x)}
 \qquad(x>2X_0\text{ sufficiently large}). 
\]
For the dyadic sequence \(x=2^j\), the right sides are summable exactly when the displayed integral converges (compare on each dyadic block by \(L(2x)/L(x)\to1\)). Only finitely many \(j\) are excluded by \(x\le2X_0\) on any trajectory. Conditional Borel–Cantelli proves finiteness. Finally for \(L(x)=(\log\log x)^\beta\) the integral is, after the substitution \(u=\log\log x\), \(\int^\infty u^{-\beta}du\). This yields the claimed sharp phase transition.
