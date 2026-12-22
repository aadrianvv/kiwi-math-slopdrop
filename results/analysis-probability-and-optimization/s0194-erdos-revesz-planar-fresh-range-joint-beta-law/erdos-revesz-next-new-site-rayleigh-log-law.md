# The Rayleigh logarithmic law for the planar wait to a new site
Research manuscript. [Erdős–Révész, *Problems and results on random walks* (1987), §3.2, Question 20, printed p. 64](https://old.renyi.hu/~p_erdos/1987-26.pdf#page=6) asks for the wait after step \(n\) until a simple random walk visits a new site. For the planar walk, [Dembo–Peres–Rosen, *Annals of Probability* 35 (2007), Theorem 1.4 and §7](https://www.math.csi.cuny.edu/~rosen/82-large-disc.pdf#page=3) previously proved the rare-time almost-sure limsup \(\limsup_n \log Z_n/\log n=1/2\); that is not claimed here. The exact centered-disc cover law is the earlier [Dembo–Peres–Rosen–Zeitouni, *Annals of Mathematics* 160 (2004), Theorem 1.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=4), which we use. [Régnier et al., *Nature Communications* 14 (2023), definition and Figure 1](https://www.nature.com/articles/s41467-023-36233-5) study intervals starting at the \(n\)-th **discovery**, not the forward wait from deterministic step \(n\). Targeted searches on the exact wait, the proposed original problem, and typical planar discovery gaps turned up no earlier logarithmic distribution or the conditional comparison below.

Let \(\mathcal R_n=\{S_0,\ldots,S_n\}\) and \(\mathcal F_n=\sigma(S_0,\ldots,S_n)\). Write
\[
 Z_n=\inf\{j\ge1:S_{n+j}\notin\mathcal R_n\},\qquad
 A_n=1\vee\sup\{r\in\mathbb N_0:B_r(S_n)\subseteq\mathcal R_n\},
\]
where \(B_r\) is the Euclidean lattice ball. The source's literal list starts at \(S_1\) instead of \(S_0\); all statements hold also with this convention, by taking a reverse history of length \(n-1\) instead of \(n\). For planar SRW the actual two versions also agree eventually almost surely, by recurrence to \(S_0\).

**Theorem.** For simple random walk on \(\mathbb Z^2\), for each \(u>0\),
\[
 \mathbb P\{\log Z_n>u\sqrt{\log n}\}\longrightarrow e^{-u^2},             \tag{1}
\]
and the conditional tail probability given \(\mathcal F_n\) satisfies the following stronger asymptotic in \(L^1\):
\[
 \mathbb P\{\log Z_n>u\sqrt{\log n}\mid\mathcal F_n\}
 -
 {\bf1}_{\{B_{\exp((u/2)\sqrt{\log n})}(S_n)\subseteq\mathcal R_n\}}
 \ \longrightarrow 0.                                                  \tag{2}
\]
In particular \((\log Z_n-2\log A_n)/\sqrt{\log n}\to0\) in probability. At any finite set of distinct positive macroscopic times (integer parts of distinct positive multiples of \(n\)), the normalized logarithmic waits converge jointly to independent variables with the tail in (1). For a trajectory observed at steps \(2,\ldots,n\), the empirical tail at every fixed \(u>0\) converges in \(L^2\) to \(e^{-u^2}\).

## 1. Deterministic-time reversal and translated-disc coverage
Relative to \(S_n\), the reversed past \(X_i=S_{n-i}-S_n\), \(0\le i\le n\), and the future \(Y_j=S_{n+j}-S_n\), \(j\ge0\), are independent standard walks starting at zero. Survival \(Z_n>m\) means that \(Y\) has avoided the sites not in \(X[0,n]\) through elapsed time \(m\).

We record two potential-kernel consequences. Let \(\tau_R\) be first exit from \(B_R(0)\), and let \(G_R(x,y)\) count expected visits to \(y\) before exit. The planar potential kernel has \(a(z)=\kappa\log(|z|\vee1)+O(1)\), \(\kappa=2/\pi\); the standard identity \(G_R(x,y)=\mathbb E_x a(S_{\tau_R}-y)-a(x-y)\) therefore yields, uniformly over \(x\in B_R,\ y\in B_{R/2}\),
\[
 G_R(x,y)=\kappa\big[\log R-\log(|x-y|\vee1)\big]+O(1).                  \tag{3}
\]
For a primary textbook reference see [Lawler–Limic, *Random Walk: A Modern Introduction*, Chapters 4 and 6](https://www.math.uchicago.edu/~lawler/srwbook.pdf); the same estimate is used in DPR §7. Also \(\sup_{x\in B_R}\mathbb E_x\tau_R\le(R+1)^2\) by stopping the martingale \(|S_j|^2-j\) first at bounded times. In particular uniformly for \(|z|\le \exp(O(\sqrt{\log n}))\), the probability to hit zero from \(z\) before \(\sqrt n\) tends to one: use (3) and \(\mathbb P_z(H_0<\tau_R)=G_R(z,0)/G_R(0,0)\) for \(R=n^{1/8}\), then the exit-time bound.

Put \(r=r_n=\exp(x\sqrt{\log n})\), \(x>0\) fixed. For any deterministic \(z_n\in\mathbb Z^2\) with \(|z_n|\le C r\) and any fixed \(a>0\), the probability that \(X[0,n]\) covers \(B_{ar}(z_n)\) tends to \(e^{-4x^2}\). For a centered disk this is the DPRZ law with \(\log n/(\log(ar))^2\to1/x^2\), by monotonicity and continuity of the quoted limit. For a translated disk, covering a larger fixed multiple of \(B_r(0)\) gives the same lower limit by containment. For the upper limit start at \(z_n\) and wait to hit 0. With probability \(1-o(1)\) this happens by \(\sqrt n\). By the strong Markov property,
\[
 \mathbb P_{z_n}\{B_{ar}(z_n)\text{ covered by }n+\lfloor\sqrt n\rfloor\}
 \ \ge\ \mathbb P_{z_n}(H_0\le\lfloor\sqrt n\rfloor)
          \,\mathbb P_0\{B_{ar}(z_n)\text{ covered by }n\}.
\]
The left side is a centered-disc law again, with unchanged limit. This argument also applies with \(n-1\) for the other convention. In particular it does not discard visits from before the first hit of the translated center.

## 2. Many well-separated holes with no independence assumption
For every fixed integer \(M\), place \(M\) deterministic disks of radius \(a_M r\) inside the annulus \(B_{2r}(0)\setminus B_{r/2}(0)\), with pairwise distances at least \(c_M r\), for constants \(a_M,c_M>0\) (for example take a row of evenly spaced centers near height \(r\)). Let \(D_n\) be the event that the past covers \(B_{3r}(0)\). Covering the larger disk implies covering each subdisk, and all \(M+1\) cover probabilities have the same limit \(e^{-4x^2}\) by §1. Thus
\[
 \mathbb P\bigl(D_n^c,\ \text{at least one subdisk fully covered}\bigr)
 \le\sum_{j=1}^M\big[\mathbb P(\text{subdisk }j\text{ covered})-
                       \mathbb P(D_n)\big]\longrightarrow0.             \tag{4}
\]
This is a finite-family comparison of nested events, not an independence or a planar late-point fractal estimate.

On \(D_n^c\) outside the error in (4), choose a past-measurable unvisited site \(y_j\) in every subdisk, for example their lexicographic first. They lie at distances comparable to \(r\) from 0 and to each other, with constants allowed to depend on \(M\). For a fixed \(\gamma>0\) let \(R=r^{1+\gamma}\), and set \(D=\log(R/r)\). For \(F=\{y_1,\ldots,y_M\}\), strong Markov at the first hit of \(F\) gives
\[
 \mathbb P_0(H_F<\tau_R)
 \ge \frac{\sum_j G_R(0,y_j)}
          {\sup_i\sum_j G_R(y_i,y_j)}
 \ge \frac{M D-O_M(1)}{\log R+(M-1)D+O_M(1)}.                          \tag{5}
\]
Both the lower numerator and upper denominator follow directly from (3); in particular only the diagonal term retains \(\log R\) rather than \(\log(R/r)\). As \(r\to\infty\), the lower bound tends to \(M\gamma/(1+M\gamma)\). It is uniform in the choices of unvisited sites. The future \(Y\) is independent of the past, so (5) applies conditional on all those choices.

Fix \(u>0\) and \(m=\lfloor\exp(u\sqrt{\log n})\rfloor\). For the lower radius comparison in the waiting problem, set \(r_+=\exp((u/2+\eta)\sqrt{\log n})\). Doob's inequality applied to \(|Y_j|^2\) shows that the future stays inside \(B_{r_+}\) through time \(m\) with probability tending to one. Hence
\[
 \mathbb P(Z_n\le m,\ B_{r_+}(0)\subseteq X[0,n])\longrightarrow0.       \tag{6}
\]
For the upper comparison take \(r=\exp((u/2-\eta)\sqrt{\log n})\), \(0<\eta<u/2\), and \(\gamma>0\) so small that \(R^2/m\to0\). Then \(Y\) exits \(B_R\) by time \(m\) with probability tending to one. By (4) and (5), on \(D_n^c\) it encounters an unvisited site by time \(m\) except for an error of limsup at most \(1/(1+M\gamma)\). Letting \(M\to\infty\) after \(n\), we have
\[
 \mathbb P(Z_n>m,\ B_{3r}(0)\not\subseteq X[0,n])\longrightarrow0.        \tag{7}
\]
Comparisons (6) and (7), the centered cover law, and continuity as \(\eta\downarrow0\) show that the events \(Z_n>m\) and coverage of \(B_{\exp((u/2)\sqrt{\log n})}(0)\) by the reversed past have symmetric-difference probability tending to zero. This proves (1); conditioning the same comparison on the original past proves (2). The possible unit rounding in \(A_n\) has vanishing normalized logarithm. A finite grid of thresholds, using tightness and the continuous limiting tail, now gives \((\log Z_n-2\log A_n)/\sqrt{\log n}\to0\) in probability. At \(u=0\) the tail tends to one by the bound at every positive \(u\downarrow0\).

## 3. Several deterministic observation times
For \(j=\lfloor t n\rfloor\), \(t>0\) fixed, truncate its reverse past to the latest \(L_n=\lfloor n/\log n\rfloor\) increments. At radius \(\exp((u/2)\sqrt{\log j})\), the truncated and full cover events have the same limiting probability since \(\log L_n/\log j\to1\), and the former implies the latter. They differ with probability tending to zero. At finitely many distinct positive values of \(t\), the truncated events depend on disjoint increment windows and are exactly independent. By the symmetric-difference comparison each normalized waiting-tail event can be replaced by its truncated cover event. This proves the claimed finite-dimensional independence, including different thresholds at different times. For the empirical tail, the mean tends by Cesàro to \(e^{-u^2}\); write its second moment as the integral over two uniform independent macroscopic times and apply bounded convergence using the just-proved independence off the diagonal. Thus the empirical tail converges in \(L^2\); no almost-sure empirical convergence is asserted.

## 4. The contrasting transient limiting law
For \(d\ge3\), let \(X,Y\) be independent infinite simple random walks on \(\mathbb Z^d\), both started at zero. The same time reversal shows \(Z_n\) converges in distribution to \(Z_\infty=\inf\{j\ge1:Y_j\notin X[0,\infty)\}\). In this coupling the waits for the growing truncated past are increasing and converge pointwise to \(Z_\infty\), since for every fixed \(m\) membership of the finite set \(Y[0,m]\) eventually stabilizes. The limit is finite almost surely: \(\mathbb P(Z_\infty>m)\le\mathbb P(Y_m\in X[0,\infty))\le C m^{1-d/2}\) by the first moment of visits and \(\sum_{i\ge0}p_{i+m}(0)\le C m^{1-d/2}\). The usual SRW on-diagonal bound \(p_j(0)\le C(1+j)^{-d/2}\) follows from Fourier inversion of its step characteristic function (both parity maxima are quadratic) or the standard local central limit theorem. Also \(\Pr(Z_\infty>1)>0\) because \(X_1=Y_1\) has positive probability; \(\Pr(Z_\infty=1)>0\) because a fixed neighboring site is missed by transient \(X\) with positive probability.

For an exact finite expression for each tail, average over the \((2d)^m\) length-\(m\) paths of \(Y\) and let \(F=Y[0,m]\). The summand \(\mathbb P_0(X\text{ visits all of }F)\) is the inclusion–exclusion sum \(\sum_{A\subseteq F}(-1)^{|A|}(1-\mathbb P_0(H_A<\infty))\), with \(H_\varnothing=\infty\) and hitting time including zero. For \(A\ne\varnothing\) the hitting probability is \(\sum_{y\in A}G(0,y)e_A(y)\), where \(e_A=(G(x,y))_{x,y\in A}^{-1}{\bf1}\), by the transient last-exit decomposition. This Green matrix is positive definite, for its quadratic form on a finite-support vector is the integral of the squared Fourier transform against the positive multiplier \(1/(1-\widehat{p})\). These identities characterize the transient typical law without claiming a sharp transient tail. In fact the convergence is in total variation, with upper bound \(O_d(n^{-(d-2)^2/(2d)})\): in the same coupling an inequality of waits requires either \(Z_\infty>M\) or an intersection of \(Y[0,M]\) with \(X[n+1,\infty)\), whose probabilities are bounded by \(C M^{1-d/2}\) and \(C(M+1)n^{1-d/2}\). Take \(M=\lfloor n^{(d-2)/d}\rfloor\).