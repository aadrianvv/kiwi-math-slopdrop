# The exact first-order shrinking-square threshold for two-parameter lattice zeros

**Research draft, 19 December 2026.** [Khoshnevisan–Révész 2010, *Zeros of a two-parameter random walk*, §4 Question 4, (4.5), final-author PDF p. 18](https://www.math.utah.edu/~davar/PPT/ZERO2PARWALK/Version8.pdf#page=18) ask when their upper-right square, with lower corner \((\epsilon_N N,\epsilon_N N)\), contains an exact lattice zero for all sufficiently large \(N\) when \(\epsilon_N\to0\). We give the exact first-order threshold, as well as a uniform quantitative comparison of the empty-square probability with continuum persistence, not a criterion resolving every critical or arbitrarily sparse irregular sequence.

Let \(S(i,j)=\sum_{u\le i,v\le j}X_{u,v}\) for independent fair signs at positive integer pairs. With \(L\ge0\), let
\[
 A_{N,L}=\{S(i,j)\ne0\text{ for all integer }(i,j)\in[Ne^{-L},N]^2\}.
\]
For a standard real Brownian sheet \(B\), set \(U(s,t)=e^{-(s+t)/2}B(e^s,e^t)\) on \(\mathbb R^2\), the variance-one stationary Gaussian field of covariance \(\exp[-(|s-s'|+|t-t'|)/2]\). Write
\[
 p(L)=\Pr(U\ge0\ \hbox{on }[0,L]^2),\qquad
 \theta=\lim_{L\to\infty}-L^{-2}\log p(L)\in(0,\infty).
\]
The existence and strict positivity of this *Gaussian* exponent are prior (see [Molchan, Theorem 1](https://arxiv.org/pdf/2107.14017#page=3)); the new result is its quantitative transfer to **exact zeros** of the lattice walk and the almost-sure threshold.

**Theorem.** For absolute constants \(C,\gamma>0\), uniformly for \(1\le L\le(\log N)/100\),
\[
 \big|\Pr(A_{N,L})-2p(L)\big|\le C N^{-\gamma}. \tag{1}
\]
In particular, for \(L_N\to\infty\) with \(L_N=o(\sqrt{\log N})\), the logarithmic empty-square probability is \(-(\theta+o(1))L_N^2\). Almost surely,
\[
 \limsup_{N\to\infty}
 \frac{\sup(\{0\}\cup\{L\ge0:A_{N,L}\})}{\sqrt{\log\log N}}
     =\theta^{-1/2}. \tag{2}
\]
Thus for every deterministic \(\epsilon_N>0\) tending to zero, if \(\liminf_N \log(1/\epsilon_N)/\sqrt{\log\log N}>\theta^{-1/2}\), the original squares contain zeros eventually almost surely. If the corresponding limsup is strictly smaller than \(\theta^{-1/2}\), they are empty infinitely often almost surely. The same conclusion applies to nonmonotone sequences satisfying either hypothesis.

## 1. A robust crossing produces an exact lattice zero

Put \(M=\lfloor N^{3/4}\rfloor\), \(b=2\lceil N^{1/16}\rceil\), \(T=N^{15/16}\), and \(J=\sqrt{40N\log N}\). Except on an event of probability \(O(N^{-10})\), the following holds simultaneously for both coordinate directions:
> If an even row \(i\le N-M\) has opposite signs of magnitude at least \(T\) at columns \(j_0<j_1\) in \([N^{99/100},N]\), then \([i,i+M]\times[j_0,j_1]\) contains an exact zero. The transposed statement holds for an even column.

To prove this, first bound by \(T/2\) every change \(S(i+k,j)-S(i,j)\) for \(0\le k\le M\) within \([1,N]^2\), and also its transposes. Each is a sum of at most \(MN\) signs, so Hoeffding and a union bound give failure probability \(O(N^3e^{-cN^{1/8}})\). Also every one-column jump on any row, and every transposed jump, has magnitude at most \(J\), except with probability \(O(N^2e^{-J^2/(2N)})=O(N^{-18})\).

Fix a potential witness \((i,j_0,j_1)\). On the good bounds and its initial crossing, every row \(i+rb\) through \(i+M\) has opposite endpoint signs and a column \(q_r\) in the interval with \(|S(i+rb,q_r)|\le J\), by the one-column jump bound. Define \(q_r\) whenever possible by a fixed selection rule from the **current row**, adapted to the filtration revealing all rows up to that row. A trial is active if that near-zero column exists and the endpoint signs are opposite; this is also decided before revealing the fresh \(b\) rows. At an active trial the sum at \(q_r\) changes, at the end of those rows, by an independent sum of \(bq_r\) signs conditional on this past. The old value and the increment count are both even, \(bq_r\ge 2N^{1+1/16-1/100}\), and \(J/\sqrt{bq_r}=o(1)\). The elementary binomial local limit lower bound therefore gives conditional probability at least \(c/\sqrt{Nb}\ge c' N^{-17/32}\) of hitting *exactly* zero there. This is a fixed target after the old row is observed; no conditioning on future robustness is made.

The intersection that all \(\lfloor M/b\rfloor\) trials are active and all fail is consequently bounded by \((1-c'N^{-17/32})^{\lfloor M/b\rfloor}\le e^{-c''N^{5/32}}\) by iterated conditioning. A strip with the initial crossing and good bounds but no exact zero is in this intersection. Union over the \(O(N^3)\) choices in each direction and add the two good-bound errors. This proves the claimed simultaneous statement, and avoids the incorrect implication “a sign change in one lattice row must hit zero.”

## 2. A polynomial-error lattice-to-Gaussian comparison

Use the single whole-array coupling of [Khoshnevisan–Révész–Shi 2005, Theorem 2.1 and (3.7)](https://www.math.utah.edu/~davar/PPT/ARCHIVES/crossings.pdf#page=8). With probability \(1-O(N^{-10})\), its uniform error on \([1,N]^2\) is at most \(C_0\sqrt N(\log N)^{3/2}\) (take the constant in their tail bound large). This coupling has the same Brownian sheet \(B\) for all \(N\). Set
\[
 Q=[\log N-L,\log N]^2 .
\]
By stationarity \(P(U\ge0\text{ on }Q)=p(L)\); by symmetry the constant-sign event, allowing equality, has probability \(2p(L)\). The two signs can both occur only if the field is identically zero on \(Q\), a null event.

We need two elementary controls for \(U\). First, for any translated square of side \(L\ge1\),
\[
 \left|\Pr\big(\inf_Q U\ge z\big)-p(L)\right|\le C_1 |z|L. \tag{3}
\]
Indeed regress on the normalized scalar \(G=(\int_Q U)/\sqrt{\operatorname{Var}(\int_Q U)}\). Its regression coefficient \(a(x)=\operatorname{Cov}(U(x),G)\) is at least \(c/L\) throughout \(Q\): the covariance integral at each \(x\) is bounded below by the integral over a unit-square neighborhood on its inside, and the total variance is at most \(CL^2\) by integrability of the covariance. The continuous residual field is independent of \(G\). Conditional on the residual \(R\), the event is \(G\ge\sup_{x\in Q}(z-R(x))/a(x)\); changing \(z\) from zero changes that cutoff by at most \(C_1 |z|L\). The normal density is bounded. The same conclusion holds for \(-U\).

Second, if \(0<\delta<1/2\), the oscillation over pairs at sup distance at most \(2\delta\) is at most \(C_2\delta^{1/4}\), except with probability \(C_3(L+1)^2e^{-c_3/\sqrt\delta}\), with harmless absolute changes in constants. For a direct proof cover \(Q\) by an integer-side square after translation. On dyadic grids of meshes \(2^{-l}\) with \(l\) starting at the mesh comparable to \(\delta\), all horizontal and vertical nearest-neighbor increments have variance at most \(C2^{-l}\). Their magnitudes exceed \(2^{-l/4}\) with probability at most \(2e^{-c2^{l/2}}\); take the union over \(O((L+1)^2 2^{2l})\) grid edges and all levels. Connecting two nearby points through their successive dyadic approximations and a bounded number of links at the first level gives the claimed bound by continuity and a geometric sum.

For an upper bound on lattice emptiness, take \(\delta=N^{-1/100}\) and use as a grid a product of the same list of even integers in \([Ne^{-L},N-M]\). Select that list by starting at the least and greatest allowed even integer, inserting a logarithmic mesh of spacing \(\le\delta\) between their logs, and rounding to allowed even integers (discard duplicates). Logarithmic rounding is \(O(N^{-99/100})\). The excluded top log-band has width \(O(N^{-1/4})\), so every point of \(Q\) is within sup distance \(2\delta\) of the grid for large \(N\); its size is \(O((L+1)^2\delta^{-2})\). With probability \(1-O((L+1)^2N^{-1/16+3/100})\), every unit-variance Gaussian grid value has magnitude \(>3N^{-1/16+1/100}\), by the bounded normal density. In physical coordinates this means sheet magnitude \(>3T\), since \(\sqrt{ij}\ge N^{99/100}\). On the coupling event the lattice grid has the same signs, with magnitude \(\ge T\). If its signs differ, connectedness of the product grid gives adjacent opposite signs on one of its rows or columns, and the robust crossing lemma finds a genuine zero in the full square (the \([i,i+M]\) or transposed strip stays inside). Thus lattice emptiness forces constant sign on this grid, apart from the stated errors. The modulus estimate then forces \(U\ge-C_2\delta^{1/4}\) throughout the full \(Q\), or the analogous constraint on \(-U\). By (3) the upper bound is \(2p(L)+O(N^{-\gamma})\), for example with \(\gamma=1/1000\).

Conversely if \(U\ge N^{-1/4}\) on \(Q\) (or \(-U\) does), all its lattice sheet values have that sign with magnitude at least \(N^{3/4-1/100}\), exceeding the whole-array approximation error. There can be no lattice zero. Equation (3) bounds the difference in continuum probabilities by \(O(LN^{-1/4})\); this proves (1). In fact the same inclusions give an \(O(N^{-\gamma})\) bound on the probability of the symmetric difference between \(A_{N,L}\) and the continuum constant-sign event in this coupling. The additive error is negligible compared with \(p(L_N)=\exp[-(\theta+o(1))L_N^2]\) in the stated moderate regime.

## 3. The almost-sure threshold, on the full integer clock

**Upper bound.** Fix \(q>\theta^{-1/2}\). For \(n_k=\lfloor e^k\rfloor\) and every integer \(N\in[n_k,n_{k+1}]\), the square of radius parameter \(L=q\sqrt{\log\log N}\) contains the common square
\[
 [n_{k+1}\exp(-q\sqrt{\log\log n_k}),\, n_k]^2 .
\]
This square has \(n_k\) as its upper endpoint and log-width \(q\sqrt{\log k}-1+o(1)\). Its empty probability is at most \(2k^{-\theta q^2+o(1)}+O(e^{-\gamma k})\) by (1). This is summable; eventually every common square has a zero. Monotonicity in \(L\) gives the upper bound in (2), after taking a countable sequence of \(q\)'s down to the threshold.

**Lower bound.** Fix \(0<q<\theta^{-1/2}\) and choose \(\eta>0\) with \((1+\eta)\theta q^2<1\). Take \(n_k=\lfloor\exp(k^{1+\eta})\rfloor\), \(a_k=n_k\exp(-q\sqrt{\log\log n_k})\), \(m=n_{k-1}\), and \(g_k=\log(n_k/m)\asymp k^\eta\). Then \(m/a_k\to0\). Realize the coupled sheet by its Gaussian white-noise rectangle increments. The fresh fields \(B_k(s,t)=\mathcal W((m,s]\times(m,t])\), \(m\le s,t\le n_k\), are independent across \(k\). Their normalized fields \(B_k(s,t)/\sqrt{(s-m)(t-m)}\) on \([a_k,n_k]^2\) have the Lamperti law on a square of side
\[
 L'_k=\log((n_k-m)/(a_k-m))=q\sqrt{\log\log n_k}+o(1).
\]
Set \(v_k=e^{-g_k/4}\). By (3), the fresh normalized field is at least \(v_k\) throughout its square with probability
\[
 p(L'_k)+O(v_k L'_k)=k^{-(1+\eta)\theta q^2+o(1)}.
\]
These events are independent, their probabilities have divergent sum, and they therefore occur infinitely often.

For \(s,t\ge a_k\) the discarded field is exactly
\[
 B(s,t)-B_k(s,t)=\mathcal W([0,m]\times[0,t])+\mathcal W((m,s]\times[0,m]).
\]
Each term is a one-parameter Brownian motion in its varying coordinate with variance rate \(m\). Reflection and a union bound give probability at most \(8\exp[-c v_k^2(a_k-m)^2/(m n_k)]\) that the absolute discarded field somewhere exceeds \(v_k(a_k-m)/2\). The exponent is bounded below by \(c\exp(g_k/2-2q\sqrt{\log\log n_k})\), so these probabilities are summable. The uniform lattice coupling error is also \(o(v_k(a_k-m))\) almost surely. It follows that on all but finitely many of the fresh persistence events, every lattice site of the full square \([a_k,n_k]^2\) has strictly positive value. This proves the lower bound in (2), by a countable \(q\uparrow\theta^{-1/2}\).

**Prior fence.** Molchan's Theorem 1 gives the persistence exponent for continuous stationary Gaussian fields with nonnegative integrable covariance. The 2005 strong approximation cited above includes a theorem on counts of *crossings*, not the exact-hit replacement in §1. The original 2010 question gives only the fixed positive \(\epsilon\) obstruction. The sharp leading threshold and fixed-horizon comparison above are for its literal upper-right **square** and the symmetric sign lattice. No all-sequence critical integral test or explicit numerical value of \(\theta\) is asserted.
