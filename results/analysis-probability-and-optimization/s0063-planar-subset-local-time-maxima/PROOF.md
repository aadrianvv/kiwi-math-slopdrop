# Exact planar disk-local-time maxima, including the critical stretched-log disk

**Research draft, 19 December 2026.** [Csáki–Földes–Révész (2005), *Maximal Local Time of a d-dimensional Simple Random Walk on Subsets*, pp. 687–717](https://doi.org/10.1007/s10959-005-7256-5), explicitly ask in [§5.2(1), author PDF p. 28](https://arxiv.org/pdf/math/0401233#page=28) for exact constants in their Theorem 1.2 and exact order in Theorem 1.3. We answer both disk questions: the interior polynomial and stretched-log regimes have a sharp constant equal to the original lower-bound coefficient; the critical stretched-log radius instead has different almost-sure liminf and limsup scales. The same printed item also asks for the line constant of Theorem 1.1; this manuscript makes no claim about that question.

## 1. Exact statements and known input

Let \(S\) be nearest-neighbor simple symmetric random walk from \(0\) in \(\mathbb Z^2\), let \(L_n(x)=\sum_{t=0}^{n}\mathbf1_{\{S_t=x\}}\), and let \(M(n,R)=\max_{|x|\le R}L_n(x)\), with Euclidean norm and natural logarithms. Including time zero changes maxima by at most one.

**Theorem.** For each fixed \(0<\alpha\le1/2\), almost surely
\[
  \frac{M(n,n^\alpha)}{(\log n)^2}\longrightarrow\frac{4\alpha^2}{\pi}.
  \tag{1}
\]
For each fixed \(1/2<\beta<1\), almost surely
\[
  \frac{M(n,\exp((\log n)^\beta))}{(\log n)^{2\beta}}\longrightarrow\frac4\pi.
  \tag{2}
\]
At the critical radius \(R_n=\exp(\sqrt{\log n})\), almost surely
\[
  \liminf_n\frac{M(n,R_n)}{\log n}=\frac4\pi,\qquad
  \limsup_n\frac{M(n,R_n)}{\log n\,\log\log\log n}=\frac1\pi .
  \tag{3}
\]
In particular \(M(n,R_n)/\log n\) has infinite limsup, rather than a finite limit.

The lower bounds for (1)–(2) and the first assertion of (3) were already in [Csáki–Földes–Révész, Theorems 1.2–1.3 and proofs, author PDF pp. 4–5, 17–18](https://arxiv.org/pdf/math/0401233#page=5), from the global local-time maximum \((1/\pi+o(1))(\log n)^2\) of [Dembo–Peres–Rosen–Zeitouni (2001), Theorem 1.1](https://www.math.csi.cuny.edu/~rosen/64-erdos-taylor.pdf#page=2). The \(\alpha=1/2\) case of (1) was already noted in the original proof. Their disk upper bounds were \(2\alpha/\pi\) in (1), and \((\log n)^{2\beta+\epsilon}\) in (2)–(3). The argument below proves the match for the smaller radii; at the critical radius it also separates low and high origin-local-time subsequences. Jego's [planar box-exit results, EJP 2020 §1.1](https://arxiv.org/pdf/1809.04369#page=2) treat thick points in the diffusive rescaling, not the maxima in these shrinking-in-diffusive-scale origin disks.

## 2. Annulus rounds and one-site exponential estimates

Let \(\lambda_R=\log R\) and take \(R\) sufficiently large. The initial round runs from time zero to the first exit \(\sigma_0\) from \(B(4R)\). For \(i\ge1\), put \(\eta_i=\inf\{t>\sigma_{i-1}:S_t\in B(2R)\}\) and \(\sigma_i=\inf\{t>\eta_i:S_t\notin B(4R)\}\). These times are finite by recurrence; the \(i\)-th postinitial round is \([\eta_i,\sigma_i)\). All visits to \(B(R)\) belong to these rounds. Postinitial entrance radii are in \([2R-1,2R]\), and exit radii in \((4R,4R+1]\). Write \(V_i(x)\) for the full count in round \(i\), including the start if applicable.

Use the planar simple-walk potential kernel \(a\), normalized by \(a(0)=0\), \((P-I)a=\mathbf1_{\{0\}}\), with \(a(z)=(2/\pi)\log|z|+c_0+O(|z|^{-2})\) uniformly as \(|z|\to\infty\); see [Lawler–Limic, *Random Walk: A Modern Introduction*, Theorem 4.4.4](https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=88). The martingale for \(a(S_t-x)\) minus its local-time drift gives the killed Green function
\[
 G_{B(4R)}(z,x)=\mathbb E_z a(S_{\sigma}-x)-a(z-x),
 \qquad \sigma=\inf\{t\ge0:S_t\notin B(4R)\}.
 \tag{4}
\]
For example, optional stopping at \(t\wedge\sigma\) and then bounded convergence for the potential, monotone convergence for the count, suffice. Uniformly for \(x\in B(R)\),
\[
 G_{B(4R)}(x,x)=\frac{2}{\pi}\lambda_R+O(1).
 \tag{5}
\]
For \(z\) on the entrance shell, (4) is at most an absolute constant because \(|z-x|\) and \(|S_{\sigma}-x|\) are bounded above and below by constant multiples of \(R\). Dividing by (5), using the strong Markov property at the first hit of \(x\), bounds the probability of hitting \(x\) in a postinitial round by \(C/\lambda_R\). Conditional on a hit, the count is geometric on \(\{1,2,\ldots\}\) with mean (5): after each visit, the probability of returning before exit is constant, by the Markov property. In the initial round, the same statement applies with only the trivial upper bound 1 for the hit probability.

Fix \(0<\epsilon<1\), and set \(b=(1-\epsilon)\pi/(2\lambda_R)\). Equations (4)–(5) and the geometric generating function give, uniformly in \(x\) and in allowed postinitial entrance locations,
\[
 \mathbb E e^{bV_0(x)}\le C_\epsilon,\qquad
 \mathbb E(e^{bV_i(x)}\mid\mathcal F_{\eta_i})\le1+C_\epsilon/\lambda_R
       \quad(i\ge1).
\]
Indeed if \(q\) is the geometric success parameter, \(q=(\pi/(2\lambda_R))(1+O(1/\lambda_R))\); \(1-(1-q)e^b\ge c_\epsilon q\) for large \(R\), so the conditional geometric moment is bounded. Iterating over the nested stopping times and bounding the number of lattice sites by \(CR^2\) yields, for every integer \(m\ge0\),
\[
 \Pr\!\left(\max_{x\in B(R)}\sum_{i=0}^m V_i(x)\ge u\right)
 \le C_\epsilon\exp\!\left(2\lambda_R-bu+C_\epsilon m/\lambda_R\right).
 \tag{6}
\]
No independence of random entrance points is asserted or needed.

We also need a lower one-round estimate at \(0\). For any entrance \(z\) on the same shell, \(\mathbb E_z a(S_\sigma)-a(z)=(2/\pi)\log 2+o(1)\). Equations (4)–(5) now give a hit probability at least \(c/\lambda_R\), and given a hit, a geometric count at least \(c'\lambda_R\) with probability at least \(c''>0\). Hence for some absolute \(c_1>0\),
\[
  \mathbb E(e^{-V_i(0)/\lambda_R}\mid\mathcal F_{\eta_i})
      \le1-c_1/\lambda_R\quad(i\ge1).
\]
A second iteration and exponential Markov inequality show for every \(m\ge1\),
\[
  \Pr\!\left(\sum_{i=1}^{m}V_i(0)\le c_1m/2\right)
           \le \exp(-c_1m/(2\lambda_R)).
  \tag{7}
\]

## 3. Noncritical radii

We bound the number \(N_n\) of postinitial entrances by time \(n\), with \(R\le\sqrt n\). At each post-exit starting point \(z\) with radius in \((4R,4R+1]\), before returning to \(B(2R)\) the walk exits \(B(n)\) with probability at least \(c/\log n\), uniformly for sufficiently large \(R,n\). Indeed, \(a(S)\) is a martingale until either hit, with stopped positions in the inner shell \([2R-1,2R]\) or outer shell \((n,n+1]\). The difference between \(a(z)\) and the maximum of \(a\) on the inner shell is at least a positive constant, whereas the maximum change at the outer shell is at most \(C\log n\). Apply optional stopping in the bounded annulus. At the outer exit, the probability of hitting \(B(2R)\) in the next \(n\) steps is at most \(Cn/(n-2R)^2=o(1)\), by the martingale maximal inequality for displacement. It follows by the strong Markov property that each outside segment conditionally lasts more than \(n\) with probability at least \(c'/\log n\), regardless of whether the outer exit itself took more than \(n\) steps. To enter \(m\) rounds by time \(n\), each of the first \(m\) outside segments must be of length at most \(n\). Iteration gives
\[
  \Pr(N_n\ge m)\le(1-c'/\log n)^m .
  \tag{8}
\]
Taking \(n_j=2^j\) and \(m_j=\lceil C\log n_j\,\log\log n_j\rceil\) with \(C\) large gives a summable failure probability.

For either radius \(R_j=n_j^\alpha\) or \(R_j=\exp((\log n_j)^\beta)\) in (1)–(2), \(\lambda_{R_j}^2/(\log n_j\log\log n_j)\to\infty\). Until time \(n_j\) the count at each point is at most its count from the initial round and first \(m_j\) full postinitial rounds unless \(N_{n_j}>m_j\). With \(u=(4/\pi+\delta)\lambda_{R_j}^2\), first choose \(\epsilon>0\) small relative to \(\delta>0\) and then use \(m_j=o(\lambda_{R_j}^2)\). The right-hand side of (6) is at most \(C_\epsilon e^{-c_\delta\lambda_{R_j}}\), summable in \(j\). Borel–Cantelli gives the claimed upper bound on the mesh. Between \(n_j\) and \(n_{j+1}\) both the radius and the horizon increase, and \(\log R_{j+1}/\log R_j\to1\), so the same limit superior bound holds over all integers. Use a countable \(\delta\downarrow0\).

For completeness the known lower bound, including the critical case, follows by running the first \(k=\lfloor R_n^{2-\zeta}\rfloor<n\) steps. For each fixed \(0<\zeta<1\), the ordinary walk displacement LIL (or the bounded-increment maximal estimate on dyadic blocks) implies \(\max_{t\le k}|S_t|\le k^{1/2+o(1)}<R_n\) eventually almost surely. Thus \(M(n,R_n)\) is at least the global maximum of the local times at time \(k\). The known limit of that global maximum gives the lower coefficient \((2-\zeta)^2/\pi\) in units \((\log R_n)^2\); take a countable \(\zeta\downarrow0\).

## 4. Critical radius: the lowest subsequences

In this section write \(R_t=\exp(\sqrt{\log t})\). For the dyadic interval \([2^j,2^{j+1}]\) use the single larger radius \(\widehat R_j=R_{2^{j+1}}\) and put \(\widehat\lambda_j=\log\widehat R_j\). Fix \(\delta>0\). Choose \(\epsilon>0\) in (6) sufficiently small relative to \(\delta\), and then choose a fixed \(\eta>0\) sufficiently small relative to \(\delta,\epsilon\). Use \(m_j=\lceil\eta\widehat\lambda_j^2\rceil\). From (6) with \(m=m_j+1\) and \(u=(4/\pi+\delta)\widehat\lambda_j^2\), and from (7) with \(m=m_j\), the two failure probabilities are bounded by constants times \(e^{-c\widehat\lambda_j}\), summable since \(\widehat\lambda_j\asymp\sqrt j\). Consequently almost surely, for all large \(j\):

1. The maximal count in the initial and first \(m_j+1\) full postinitial rounds in this radius is at most \((4/\pi+\delta)\widehat\lambda_j^2\).
2. The first \(m_j\) full postinitial rounds together have more than \(c_1m_j/2\) visits to zero.

Both events concern full stopping-time rounds at a fixed deterministic mesh radius. If for any actual integer \(t\in[2^j,2^{j+1}]\) one has \(L_t(0)\le c_1m_j/2\), at most \(m_j\) postinitial rounds have entered: entrance of round \(m_j+1\) would force completion of the previous \(m_j\) and violate the local-time bound. Thus conclusion 1 bounds \(M(t,R_t)\) simultaneously at every such \(t\).

Almost surely a sequence \(t\to\infty\) of this kind exists. Let \(\rho_i\) be the successive strictly positive return times to zero, with \(\rho_0=0\). The independent return lengths \(T_i=\rho_i-\rho_{i-1}\) satisfy \(\Pr(T_i>u)\sim \pi/\log u\). To recall the normalization, \(p_{2k}(0,0)\sim1/(\pi k)\), by the central binomial formula; renewal gives
\[
 \sum_{m\ge0}\Pr(T_i>m)s^m
   = \big[(1-s)\sum_{m\ge0}p_m(0,0)s^m\big]^{-1}.
\]
The monotone Tauberian theorem gives the stated tail. The sum of \(\Pr(T_i>\exp(i\log(i+1)))\) diverges, so the independent Borel–Cantelli lemma gives infinitely many such \(i\). At \(t=\rho_i\) for those \(i\) we have \(L_t(0)=i+1=o(\log t)\). In the dyadic interval of \(t\), \(\widehat\lambda_j^2/\log t\to1\), so \(L_t(0)\le c_1m_j/2\) for all these sufficiently large \(i\). The first conclusion therefore gives \(\liminf M(t,R_t)/\log t\le4/\pi+\delta\). Take a countable \(\delta\downarrow0\) and use the known lower bound proved above.

## 5. Critical radius: the highest subsequences

[Erdős–Taylor's origin upper/lower test, as stated in Csáki–Földes–Révész Theorem A](https://arxiv.org/pdf/math/0401233#page=2), gives
\[
 \limsup_n\frac{L_n(0)}{\log n\,\log\log\log n}=\frac1\pi
 \quad\text{a.s.}
 \tag{9}
\]
Indeed their integral test with \(g(x)=c\log\log\log x\) reduces under \(v=\log\log x\) to \(\int^\infty c\log v\, v^{-c}\,dv\), which converges precisely for \(c>1\). This already gives the lower bound for the second assertion of (3).

For its upper bound, fix \(x\ne0\) and let \(Y_i(x)\) count its visits in the \(i\)-th full origin excursion \([\rho_{i-1},\rho_i)\). By [Csáki–Földes–Révész Facts 2–3, pp. 7–8](https://arxiv.org/pdf/math/0401233#page=7), these are iid over \(i\), with
\[
 \Pr(Y_i(x)=0)=1-p_x,\qquad
 \Pr(Y_i(x)=k)=p_x^2(1-p_x)^{k-1},\quad k\ge1,
\]
where \(p_x\) is the probability of hitting \(x\) on the first excursion. Uniformly for \(0<|x|\le R\) and large \(R\), \(p_x\ge c/\log R\) (the finitely many unit-radius sites have a fixed positive lower bound). The expectation of \(Y_i(x)\) is 1. For \(0\le b\le p_x/4\), the geometric generating function, or direct summation, gives \(\mathbb E[(Y_i(x)-1)^2e^{b\max(Y_i(x)-1,0)}]\le C/p_x\): for the second moment in the positive part use \(1-(1-p_x)e^b\ge c'p_x\) and sum the resulting geometric series with weights \(k^2\). Taylor's inequality then yields
\[
  \log\mathbb E e^{b(Y_i(x)-1)}\le C b^2/p_x.
\]
With \(b=c_\delta/\log R\), chosen proportional to any fixed \(0<\delta<1\) and small enough, exponential Markov and the site count give
\[
 \Pr\!\left(\max_{0<|x|\le R}\sum_{i=1}^{m}Y_i(x)>(1+\delta)m\right)
   \le C\exp\!\left(2\log R-c'\delta^2m/\log R\right).
 \tag{10}
\]

Fix \(\epsilon>0\), and at \(n_j=2^j\) use the deterministic integer
\[
  m_j=\left\lceil(1+\epsilon)\pi^{-1}\log n_j\,\log\log\log n_j\right\rceil+2.
\]
By (9), eventually the first \(m_j\) excursions include all visits up to \(n_j\) at nonzero sites, including the unfinished excursion if any (the number of completed excursions is \(L_{n_j}(0)-1\)). At \(0\) the bound \(L_{n_j}(0)\le m_j\) is already known. Use (10) at \(R=R_{n_j}\); because \(m_j/(\log R_{n_j})^2\to\infty\), its right-hand side is summable. Thus eventually \(M(n_j,R_{n_j})\le(1+\delta)m_j\) almost surely. Monotonicity in the time and the radius extends this upper bound with a \(1+o(1)\) factor to intervening integer horizons, since consecutive normalizations \(\log n_j\,\log\log\log n_j\) have ratio tending to one. Countable \(\delta,\epsilon\downarrow0\) completes (3).
