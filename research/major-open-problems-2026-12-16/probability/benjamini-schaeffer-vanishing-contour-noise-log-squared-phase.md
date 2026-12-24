# Vanishing contour-bit noise on quadrangulations: the \((\log n)^{-2}\) scale

**Theorem.** Use the [conditioned contour-bit and shared-label coupling](benjamini-schaeffer-contour-noise-joint-brownian-maps.md) for two uniform rooted pointed quadrangulations with \(n\) faces. Before the endpoint conditioning let \(\varepsilon_n=(1-\rho_n)/2\) be the bit-flip probability, and assume \(\varepsilon_n\to0\). Scale graph distances by \((9/(8n))^{1/4}\).
* If \(\varepsilon_n(\log n)^2\to0\), the two labeled contours and maps converge jointly to **the same** Brownian-snake code and the same Brownian map.
* If \(\varepsilon_n(\log n)^2\to\infty\), the two contours converge to **the same** Brownian excursion, but their labels converge to independent Brownian snakes conditional on that excursion. The joint maps, pointed radii, and intrinsic diameters are those obtained from the two independent label fields on this common continuum tree. In particular there is positive asymptotic probability bounded away from zero of a downward median crossing of the diameter, although the flip probability tends to zero.

This is a sharper scope for [Benjamini's ICM 2010 §3 introductory question (6), printed p. 2179](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2010.4/ICM2010.4.pdf#page=15) in the specifically defined balanced-before-Vervaat model. It does not identify the finite positive \(\varepsilon_n(\log n)^2\) window or impose a result on other encodings. The previous note supplies the exact marginal bijection, conditional label-array argument, Le Gall same-code metric identification, and median comparison; only the uniform small-noise probability arguments are new here.

## 1. Two complementary bounds on quadrant survival

Ignore the global bridge constraints for now. At each raw time put \(U=(X^1+X^2)/2\) and \(V=(X^1-X^2)/2\) for the corresponding partial sums. With probability \(1-\varepsilon\) only \(U\) moves (a fair sign), and with probability \(\varepsilon\) only \(V\) moves (a fair sign); all choices are independent between times. Start at \((0,0)\), and let \(E_m=\{U_j\ge |V_j|\text{ for }0\le j\le m\}\). For \(0<\varepsilon\le1/16\) we prove with absolute constants
\[
\begin{split}
 \Pr(E_m)&\le \frac{C}{\sqrt{m+1}}\,
           \exp[-c\sqrt\varepsilon\log(1+\varepsilon m)],              \tag{1}\\
 0\le \Pr(\min_{j\le m}X_j^1\ge0)-\Pr(E_m)
 &\le \frac{C}{\sqrt{m+1}}\,
          \sqrt{\min\{1,C\sqrt\varepsilon\log(m+2)\}}.                 \tag{2}
\end{split}
\]
Here and below \(X_j^a\) inside a survival event denotes the coordinate partial sum (one of \(U_j+V_j,U_j-V_j\)). The same bound in (2) holds for the second coordinate.

Kill when \(U\) enters the negative integers and perform the Doob transform \(h(u)=u+1\), writing \(\Pr^\uparrow\). The choice of which coordinate moves is **still an independent Bernoulli clock** under this law: on a move of \(U\), the two transformed sign probabilities sum to one by harmonicity; moves of \(V\) leave \(h\) unchanged. Conditional on the entire move clock, \(U\) at its active steps is ordinary simple walk transformed by \(h\), independent of the simple walk \(V\) at its own active steps. In particular, if \(Y=U+1\),
\[
 E^\uparrow(Y_{s+t}^2\mid U_s,V_s)=Y_s^2+3(1-\varepsilon)t             \tag{3}
\]
since the squared \(h\) coordinate gains exactly 3 per active \(U\)-step in expectation. Two other elementary facts used below are:
* From \(u>b\ge0\), the transformed probability of hitting \(b\) within \(l\) active \(U\)-steps is \((b+1)/(u+1)\) times the untransformed simple-walk probability of that hit by step \(l\), by the stopped \(h\)-transform. In particular its eventual probability is \((b+1)/(u+1)\); from \(u\le b\) the event of reaching \([0,b]\) already holds.
* Untransformed \(U\)-survival from \(u\ge0\) for \(l\) raw steps is at most \(C(u+1)/\sqrt{l+1}\) uniformly in \(\varepsilon\le1/16\). Conditional on its binomial active count \(J_l\), this is the standard simple-walk reflection bound \(C(u+1)/\sqrt{J_l+1}\); the chance \(J_l<l/2\) is exponentially small.

### 1a. A uniform small killing hazard gives (1)

Here is a lower bound on failure under \(\Pr^\uparrow\) within the block from integer \(t\) to \(2t\). If \(\varepsilon t\ge A_0\) for a sufficiently large absolute constant and \(Y_t^2/t\le8\), then the conditional probability of hitting \(U<|V|\) in this block is at least \(c_0\sqrt\varepsilon\), **uniformly** over the past and \(V_t\).

To prove the bound, take move-clock realizations with at least \(\varepsilon t/10\) moves of \(V\) in the first \(\lfloor t/4\rfloor\) steps and at least \(\lfloor t/4\rfloor\) moves of \(U\) in the remainder. These have probability bounded below by the binomial concentration inequalities. For every such realization, the conditional second moment of \(Y\) at the intermediate time is at most \((8+1)t\) by the per-active-step version of (3). Thus there is conditional probability at least \(3/4\) that it is at most \(6\sqrt t\). Put \(b=\lfloor\kappa\sqrt{\varepsilon t}\rfloor\) for a sufficiently small fixed \(\kappa>0\), and take \(A_0\) large so \(b\ge1\). If \(U\le b\) at the intermediate time, use that time; otherwise, by the first elementary fact, the chance it reaches \(b\) within the next \(\lfloor t/4\rfloor\) active steps is at least \(c(b+1)/\sqrt t\ge c'\sqrt\varepsilon\). The untransformed probability in that fact has an absolute positive lower bound here by a one-sided simple-walk CLT from distance at most \(6\sqrt t\) (large \(A_0\) avoids finite short lengths). At the resulting candidate time, determined by the clock and the \(U\) path alone, at least \(\varepsilon t/10\) \(V\)-steps have occurred in the block. The maximal binomial atom bounds the conditional probability that \(V\) is in \([-b,b]\) by \(C(b+1)/\sqrt{\varepsilon t}\le1/2\) after choosing \(\kappa\) small and \(A_0\) large. This is uniform in its starting value, and \(V\)'s internal signs are independent of the candidate time given the clock. Thus \(U\le b<|V|\) at that time with the required probability. Conditioning on past successful tests does not enter this block proof.

To include large \(U_t\), set \(F_t=Y_t^2/t\) and \(W_t=1+a\sqrt\varepsilon F_t\), with a fixed sufficiently small \(a>0\). From (3),
\[
 E^\uparrow[W_{2t}\mid\mathcal F_t]=1+a\sqrt\varepsilon(F_t/2+3(1-\varepsilon)/2).
\]
Since \(W_{2t}\ge1\), discarding the paths failing within the block subtracts at least their probability. For \(F_t\le8\) the hazard bound gives a loss \(c_0\sqrt\varepsilon\), dominating the positive drift \(3a\sqrt\varepsilon/2\) for small \(a\). For \(F_t\ge8\), the drift alone is negative by at least \(a\sqrt\varepsilon F_t/4\). These bounds imply, for a fixed \(c_1>0\) in both cases,
\[
 E^\uparrow[W_{2t}\mathbf1_{\{\text{no failure in }(t,2t]\}}\mid\mathcal F_t]
                 \le(1-c_1\sqrt\varepsilon)W_t,\qquad t\ge A_0/\varepsilon .
\]
For the large-state case use \(a F_t/4\ge c_1(1+a\sqrt\varepsilon F_t)\) by reducing \(c_1\). Iterating from \(t_0=\lceil A_0/\varepsilon\rceil\), using \(E^\uparrow W_{t_0}\le C\) from (3), gives \(\Pr^\uparrow(E_l)\le C\exp[-c\sqrt\varepsilon\log(1+\varepsilon l)]\) for all \(l\); for \(l< t_0\) the right side is bounded below by a positive constant after changing \(C\). In the original law, keep the full cone test only to time \(l=\lfloor m/2\rfloor\) and \(U\)-survival for the rest. The second elementary fact and the stopped transform give
\[
 \Pr(E_m)\le E^\uparrow\!\left[\mathbf1_{E_l}
       \frac{\Pr_{U_l}(U\text{ survives }m-l)}{U_l+1}\right]
     \le \frac C{\sqrt{m+1}}\Pr^\uparrow(E_l).
\]
This proves (1).

### 1b. An upper failure bound gives (2)

Under \(\Pr^\uparrow\), the chance of any failure by time \(m\) is at most \(C\sqrt\varepsilon\log(m+2)\). To check this, at a dyadic block \([t,2t]\), \(t\ge1\), fix the move clock and let \(B=\max_{j\le2t}|V_j|\). Failure is impossible when \(B=0\); otherwise it requires \(U\) to reach \([0,B]\) after \(t\). The eventual transformed hitting ratio bounds this chance by \((B+1)/(U_t+1)\), allowing values larger than one. The two variables are independent conditional on the clock. If \(K_{2t}\) counts \(V\)-moves by \(2t\) and \(J_t\) counts \(U\)-moves by \(t\), Doob's inequality and the stopped transform show, respectively,
\[
 E[(B+1)\mathbf1_{\{B>0\}}\mid\text{clock}]\le C\sqrt{K_{2t}},
 \qquad
 E^\uparrow[(U_t+1)^{-1}\mid\text{clock}]
                 \le C/\sqrt{J_t+1}.
\]
The expectation of their product is \(O(\sqrt\varepsilon)\): on \(J_t\ge t/2\) use \(E K_{2t}=2\varepsilon t\) and Jensen; on the complement use the bound \(\sqrt{2t}\) and \(\Pr(J_t<t/2)\le(4\varepsilon)^{t/2}\). The first step has failure probability \(\varepsilon\). A dyadic union bound now proves the claim.

Also \(E^\uparrow[(U_m+1)^{-2}]\le C/(m+1)\). Conditional on \(J_m=j\), this expectation equals \(E_0[(S_j+1)^{-1};\min_{i\le j}S_i\ge0]\) for untransformed simple walk \(S\). Its killed density at \(y\ge0\) of compatible parity is
\[
 p_j(y)-p_j(y+2)=\frac{2(y+1)}{j+y+2}p_j(y)
\]
by reflection and the binomial ratio. Dividing by \(y+1\) and summing gives \(C/(j+1)\). Averaging the binomial active count proves the bound, also for \(m=0\). By Cauchy–Schwarz and the transform, original \(U\)-survival but failure of the pair cone has probability at most \(C(m+1)^{-1/2}\sqrt{\min(1,C\sqrt\varepsilon\log(m+2))}\). The one-coordinate survival probability is no larger than untransformed \(U\)-survival, since \(U\) is a simple walk run for at most \(m\) active steps, whereas each coordinate is simple walk for \(m\) steps. This proves (2).

## 2. Degenerating-covariance bridge comparison

With the two raw totals set to \(-1\), the endpoint condition is \((U_M,V_M)=(-1,0)\), \(M=2n+1\). Uniformly for \(0\le\varepsilon\le1/16\), the maximum atom of \((U_j,V_j)\) is at most \(C/\sqrt{(j+1)(1+\varepsilon j)}\). Indeed, conditional on \(K\sim\mathrm{Bin}(j,\varepsilon)\) \(V\)-moves, the two active sums are independent with atom bound \(C/\sqrt{(j-K+1)(K+1)}\). Split at \(K=j/2\), using binomial concentration and \(E[(K+1)^{-1/2}]\le C/\sqrt{1+\varepsilon j}\). At odd \(M\),
\[
     \Pr(U_M=-1,V_M=0)\ge c/\sqrt{M(1+\varepsilon M)}.
\]
If \(\varepsilon M\) is bounded by a fixed large constant, use the event \(K=0\) and the simple-walk atom at \(-1\). Otherwise the binomial event \(K\) even and within \([\varepsilon M/2,2\varepsilon M]\) has probability bounded below (even parity alone has probability at least \(1/2\), and concentration removes less than \(1/4\)). Each conditional atom there is bounded below by the usual central binomial bound, with correct odd/even parities respectively.

It follows that the law on any array of at most \((1-\eta)M\) distinct raw indices, \(\eta>0\) fixed, has density bounded by \(C_\eta\) relative to its unconditioned iid law, uniformly in \(\varepsilon\). Comparing the initial and reversed half-words this way, the maximal inequality for the original martingale \(V\) gives \(\sup_{j\le M}|V_j|/\sqrt M\to0\) in probability as \(\varepsilon=\varepsilon_n\to0\); under the conditioned law \(V_M=0\). Each marginal raw word is still the usual uniform odd bridge. Therefore the two scaled raw paths converge jointly to the same Brownian bridge, the Vervaat cuts are within \(o_{\Pr}(M)\) in raw cyclic time, and the two rotated contours converge to the same normalized excursion. Also, the maximum circular oscillation over windows of length \(o(M)\) in each raw word is \(o_{\Pr}(\sqrt M)\), by marginal bridge tightness in the uniform topology (a wrapped sum splits at the two endpoint neighborhoods).

## 3. Decorrelation if \(\sqrt{\varepsilon_n}\log n\to\infty\)

In this regime \(\log(\varepsilon M)\sim\log M\). In the common-ancestor bound (2) of the fixed-noise note choose
\[
       m=\left\lfloor M\exp[-c\sqrt\varepsilon\log(\varepsilon M)]\right\rfloor ,
\]
where \(c\) can be the constant in (1), reduced if necessary. Then \(m/M\to0\), so the small-window oscillation contributions are \(o_{\Pr}(\sqrt M)\). The expected quadrant-window count divided by \(\sqrt M\), by the bridge comparison and (1), is at most
\[
       C\sqrt{M/m}\exp[-c\sqrt\varepsilon\log(1+\varepsilon m)]\ \longrightarrow\ 0.
\]
Indeed the logarithm of \(\sqrt{M/m}\) is half the subtracted exponent in the definition of \(m\), whereas \(\log(1+\varepsilon m)\sim\log(\varepsilon M)\). Thus common raw ancestral labels are uniformly \(o_{\Pr}(\sqrt M)\). The same conditional characteristic-function proof as in the main note gives independent limiting snakes given the common excursion. The joint distance and diameter identification from that note applies unchanged. Conditional on the excursion, each intrinsic diameter has both a lower and an upper positive-probability tail at every positive threshold (using Gaussian large values at one interior time and Gaussian small balls, respectively). This gives the positive median crossing by separated continuity thresholds exactly as in the fixed-noise result.

## 4. Stability if \(\sqrt{\varepsilon_n}\log n\to0\)

We need a different pathwise comparison. At raw circular time \(k\), for each tree let \(\mathcal A_a(k)\) consist of its raw ancestral upstep indices. These are precisely the strict backwards records in the cyclic scan of that word over the full circuit. To verify this, use rotated coordinates: the partial sums through \(M-1\) are the nonnegative Dyck path, and the total at time \(M\) is \(-1\). For any endpoint before the terminal bit, backwards strict records before reaching time zero are exactly the still-ancestral upsteps (each such edge has never been popped below its arrival height). Once the backwards scan passes the rotated time zero, the earlier wrapped heights are the heights of the Dyck path **plus one**, since the full forward word has sum \(-1\); no new low record is possible beyond time zero. This also handles the root endpoint.

At a fixed raw endpoint, a raw index \(j\) with \(\ell\) steps ahead of it until the endpoint is an ancestor exactly when its bit is upward and the next \(\ell\) cumulative sums stay nonnegative. For indices with \(\ell\le(1-\eta)M-1\), apply the bridge comparison on these \(\ell+1\) bits. A bit mismatch at \(j\) costs, under the iid raw law, at most \(C\varepsilon/\sqrt{\ell+1}\) for a disagreement (the following survival in that one coordinate is independent of the bit). With both bits upward, (2) bounds the discrepancy of the two survival tests. Thus the expected number of these disagreements, summed over \(\ell\), is at most
\[
  C_\eta\sqrt M\left[\varepsilon+
             \sqrt{\min(1,C\sqrt\varepsilon\log(M+2))}\right]
                        =o(\sqrt M) \qquad(\eta\text{ fixed}). 
\]
The excluded indices with \(\ell>(1-\eta)M-1\) form a raw circular interval of length at most \(\eta M+2\). In each word the arrival heights of ancestral indices in any such interval are distinct within its pieces in the rotated word; there are at most two pieces and in each the count is bounded by one plus the oscillation. The discarded counts divided by \(\sqrt M\) therefore vanish in probability as \(\eta\downarrow0\) after \(n\to\infty\), by marginal bridge tightness. We obtain \(|\mathcal A_1(k)\triangle\mathcal A_2(k)|=o_{\Pr}(\sqrt M)\) at any deterministic raw endpoint, with uniform bounds in the endpoint.

To make this conclusion uniform, use a fixed finite grid of raw times first. In a single contour, for any two raw endpoints within circular distance \(\delta M\), the symmetric difference of their ancestral sets is the tree distance between the endpoints, bounded by twice the oscillation on the short segment if it avoids the Vervaat cut. If it crosses the cut, the two short pieces reach the tree root and the same upper bound follows by adding the two depths. Hence after the finite grid comparison the residual normalized error is bounded by the two circular bridge moduli at distance \(\delta M+O(1)\), which vanish in probability as \(\delta\downarrow0\). This proves uniform raw-endpoint agreement at scale \(\sqrt M\). The two Vervaat cuts are within \(o_{\Pr}(M)\); applying the same single-tree modulus bound transfers the statement to pairs of endpoints at the **same rotated contour time**.

Finally the conditional variance of the difference of the two scaled labels at such a time is \((2/3)\lambda_n^2\) times the last symmetric-difference count, hence tends to zero in probability. For finite collections of times the differences converge to zero in probability by conditional Chebyshev (truncated by one). Marginal labeled-contour tightness makes every joint subsequential limit the same code in both coordinates, and the Le Gall identification gives the same intrinsic map in both. This proves the claimed stability, including convergence in probability of the difference of the two scaled diameters to zero. At each continuity threshold of the marginal diameter law their threshold disagreements vanish; we make no such claim at a possibly atomic threshold.

The concentration and decoupling of §§1–4 use only elementary one-dimensional walk facts; no uniform-in-angle version of the fixed-cone limit theorem is assumed. The finite positive crossover window remains open in this note.
