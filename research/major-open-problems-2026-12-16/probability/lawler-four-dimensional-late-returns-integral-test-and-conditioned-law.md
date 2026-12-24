# Last returns to the past of a four-dimensional walk: an integral test and a marked rare-event law

Research draft, 19 December 2026. Companion to [the almost-sure cut-clock cluster sets](lawler-croydon-shiraishi-four-dimensional-cut-clock-almost-sure-obstruction.md), not a new independent placement. Lawler's [1996 paper, p. 3](https://emis.de/ft/42354#page=3) already uses a fixed-factor single return across a long gap, and [his 1991 book, Theorem 4.3.6(i), p. 128](https://doi.org/10.1007/978-1-4757-2137-9) gives exactly the fixed-ratio scalar equivalent in (4), after the path reversal explained below. The additions here are the full monotone-gauge test, the unbounded-ratio equivalent, and the Brownian-mark conditional law. The older upper bound for **absence of any cut time** on a prescribed small window is a different event: [Lawler, Lemma 7.7.4, as restated in the four-dimensional UST paper, Lemma 2.15](https://link.springer.com/article/10.1007/s00220-024-05067-7). Here a single return is used only as a sufficient obstruction to a cut.

Let \(S\) be simple random walk on \(\mathbb Z^4\), \(R_n=S[0,n]\), and
\[
  D(n)=\max\{j\ge n:S_j\in R_n\}.
\]
Transience makes this finite for each \(n\). For any finite \(A\), put \(e_A(x)=\mathbf1_{\{x\in A\}}\Pr_x(\tau_A^+=\infty)\), \(\operatorname{Cap}(A)=\sum_x e_A(x)\), with \(\tau_A^+\) starting at time one. The primary capacity input is [Asselah–Schapira–Sousi, *Capacity of the range of random walk on \(\mathbb Z^4\)*, Theorem 1.1 and (1.4)](https://math.univ-lyon1.fr/~schapira/articlespdf/AOP.CLTd4.pdf): \((\log n/n)\operatorname{Cap}(R_n)\to c_*=\pi^2/8\) almost surely and its expectations converge to the same constant. Thus the convergence also holds in \(L^1\), by nonnegativity. The standard simple-walk heat estimate is \(\sup_x p_t(x)\le C(1+t)^{-2}\), with \(p_t(0)\asymp t^{-2}\) on even times.

## Proposition 1. Exact almost-sure integral test

For every fixed nondecreasing \(f:[3,\infty)\to[1,\infty)\) with finite values,
\[
 \Pr\bigl(D(n)\ge n f(n)\ {\rm i.o.}\bigr)=
 \begin{cases}
 0,&\displaystyle \int_3^\infty \frac{dx}{x\log x\, f(x)}<\infty,\\[4pt]
 1,&\displaystyle \int_3^\infty \frac{dx}{x\log x\, f(x)}=\infty .
 \end{cases}                                                     \tag{1}
\]
The event is for integer \(n\) and a real threshold, or equivalently its ceiling. No regular variation is needed. The probability-one assertion is for each prescribed \(f\), not simultaneously for functions selected from the path.

**Last-exit bound.** If the finite target \(A\) is known at time \(t\), the Markov property gives for \(h\ge1\)
\[
 \Pr(\exists j\ge t+h:S_j\in A\mid\mathcal F_t)
 =\sum_{y\in A} e_A(y)\sum_{\ell\ge h}p_\ell(y-S_t)
 \le \frac{C\operatorname{Cap}(A)}{h}.                              \tag{2}
\]
The identity counts the unique last \(A\)-visit at each candidate time and then sums. It holds without a lower bound on distance from the present point to \(A\).

**Convergent part.** Use \(L_k=4^k\). The integral in (1) is equivalent by monotonicity to \(\sum_k 1/[k f(2L_k)]\); one can bound the integral on \([2L_k,2L_{k+1}]\) by its endpoint values of \(f\) times \(\asymp 1/k\), shifting \(k\) by one on the lower bound. If \(2L_k\le n<2L_{k+1}\) and \(D(n)\ge n f(n)\), then \(D(2L_{k+1})\ge 2L_k f(2L_k)\), because the target ranges are nested and one can also write \(D(n)=\max\{j\ge0:S_j\in R_n\}\). In the convergent case \(f\to\infty\), so the latter threshold is eventually at a gap at least \(c L_{k+1}f(2L_k)\) beyond \(2L_{k+1}\). Apply (2), take expectations, and use \(E\operatorname{Cap}(R_{2L_{k+1}})\le C L_{k+1}/k\). The resulting bounds \(C/[k f(2L_k)]\) are summable.

**Divergent part.** In each block put \(L=L_k\) and \(H=H_k=\lceil 4 L_k f(2L_k)\rceil\). Use \(A_k=S[L,2L]\) and the late interval \([H,2H]\). Let \(E_k\) be the event of an intersection between these two ranges. The number \(Z\) of intersecting pairs has \(E Z\ge c L/H\) for all integers \(H\ge4L\): there are \(\asymp LH\) pairs of the required parity, and their differences lie between \(H/2\) and \(2H\). Also
\[
 E Z^2\le C (L/H)\log(2+L).                                          \tag{3}
\]
Indeed, order the two early indices, and call their gap \(a\le L\), the late pair's gap \(c'\le H\), and the intervening length \(b\ge H/2\). For independent consecutive increments of those lengths, in the aligned pairing the two sums vanish only if the increments of lengths \(a,c'\) are equal; in the nested pairing the middle increment is zero and the two outside increments sum to zero. Either probability is at most \(C H^{-2}p_{a+c'}(0)\), by symmetry and convolution. There are \(O(LH)\) choices of the two earliest indices in their respective intervals for each \(a,c'\). Now \(\sum_{a=0}^L\sum_{c'=0}^{\infty}(1+a+c')^{-2}\le C\log(2+L)\), proving (3) uniformly even for enormous \(H\). Thus \(\Pr(E_k)\ge cL/(H\log L)\) for large \(L\).

Fix \(M>c_*\), put \(G_k=\{\operatorname{Cap}(A_k)\le M L_k/\log L_k\}\), and write \(E'_k=E_k\cap G_k\). The complement of \(G_k\) does not spoil the lower estimate. Conditional on \(\mathcal F_{2L_k}\), the probability of \(E_k\) is at most \(C\operatorname{Cap}(A_k)/H_k\) by (2). The translated \(A_k\) has the law of \(R_{L_k}\); hence \(L^1\) convergence above gives
\[
  \Pr(E_k\cap G_k^c)\le
   \frac C{H_k}E[\operatorname{Cap}(A_k);G_k^c]
     =o\bigl(L_k/(H_k\log L_k)\bigr).
\]
Set \(u_k=L_k/(H_k\log L_k)\). Then \(c u_k\le\Pr(E'_k)\le C u_k\) eventually, and \(\sum_k u_k=\infty\) in the divergent case.

If \(i<k\), condition on \(\mathcal F_{\max(2H_i,2L_k)}\). Both \(E'_i\) and \(G_k\) are then known. Monotonicity of \(f\) and the factor-four grid give \(H_i\le H_k/4+1\), while \(2L_k\le H_k/2\). Thus the remaining gap before \(H_k\) is at least \(H_k/3\) for all large \(k\). By (2), on \(G_k\) the conditional probability of \(E'_k\) is at most \(C u_k\). Therefore \(\Pr(E'_i\cap E'_k)\le C\Pr(E'_i)\Pr(E'_k)\) for all large \(i<k\), with one constant. The second-moment bound for \(\sum_{k=b}^m\mathbf1_{E'_k}\), then \(m\to\infty\) and \(b\to\infty\), gives positive probability of infinitely many \(E'_k\). This is an increment tail event: deleting any finite initial increments only translates the two compared ranges for all sufficiently large \(k\), preserving intersections and early capacities. The probability is one. On \(E'_k\), \(D(2L_k)\ge H_k\ge 2L_k f(2L_k)\), proving (1).

In particular, for every \(C>0\), \(D(n)\ge C n\log\log n\) infinitely often, whereas \(D(n)\ge n(\log\log n)^{1+\varepsilon}\) only finitely often for every \(\varepsilon>0\). A witnessing return also excludes cuts between \(n\) and that return time, as in the companion; the converse for cut-free intervals is not implied.

## Proposition 2. Exact fixed-time tails and a Brownian mark limit

For every fixed \(K>1\), and for all integer \(m=m_n\) with \(m/n\to\infty\), respectively,
\[
 \Pr(D(n)\ge Kn)\sim\frac{\log(K/(K-1))}{2\log n},
 \qquad
 \Pr(D(n)\ge m)\sim\frac{n}{2(m-n)\log n}.                              \tag{4}
\]
The first equivalent is Lawler's fixed-ratio scalar result; it also holds with \(K_n\to K>1\) and threshold \(K_n n\). To see the exact priority, let \(h=m-n\) and reverse the walk up to \(n\), centering both arms at \(S_n\). The intersection test now concerns independent walks \(X[0,n]\) and \(Y[h,\infty)\), both started at zero. Translate by \(-Y_h\). The new finite arm is an independent walk restricted to \([h,h+n]\): its initial segment can be \(-Y[0,h]\) followed by the increments of \(X\), which are independent of \(Y\)'s increments after \(h\) and have the same walk law. The other arm is the independent shifted infinite future of \(Y\). [Lawler, Theorem 4.3.6(i)](https://doi.org/10.1007/978-1-4757-2137-9) now applies directly with \(a=K-1,b=K\). The marked derivation below reproduces that coefficient as a check.

There is a marked form of the first formula. Let \(X_n\) be the polygonal interpolation of \(S_{\lfloor nt\rfloor}/\sqrt n\) on \([0,1]\), and \(a_n(y)=\min\{i\le n:S_i=y\}\). Let \(B\) be Brownian motion of covariance \(tI/4\), with density \(g_t(z)\). For bounded continuous \(F\) of the path, two time marks and one location,
\[
\begin{split}
 (\log n) E\Bigl[
  F\Bigl(X_n,\frac{a_n(S_{D(n)})}{n},\frac{D(n)}n,\frac{S_{D(n)}}{\sqrt n}\Bigr);
   D(n)\ge Kn\Bigr]
 \ \longrightarrow\ 
 c_* E\int_0^1\int_K^\infty
         g_{u-1}(B_s-B_1)F(B,s,u,B_s)\,du\,ds .                     \tag{5}
\end{split}
\]
In particular, under this conditioning the pair of time marks has density
\[
 \frac{(u-s)^{-2}}{\log(K/(K-1))}\,\mathbf1_{\{0<s<1,\ u>K\}}\,ds\,du .
\]
This is a distributional limit of the original walk conditioned on the rare return, not a pathwise identification.

**Equilibrium weights in time.** Define the finite time measure
\[
 \nu_n=\frac{\log n}{n}\sum_{y\in R_n}e_{R_n}(y)\,\delta_{a_n(y)/n}.
\]
It converges weakly in probability to \(c_*\,ds\). To see this, fix a partition of \([0,1]\) into finitely many positive-length half-open intervals (include 1 in the last). The weight of each cell, after removing scale \(\log n/n\), is at most the capacity of the subrange traced by its integer times. In fact each assigned vertex is in that subrange and \(e_{R_n}(y)\le e_{\rm subrange}(y)\) there. The cell subrange has the translated law of the walk run for \(n\) times its cell length plus \(O(1)\). Each normalized cell upper bound converges in \(L^1\) to \(c_*\) times its length; their sum and \(\nu_n([0,1])=(\log n/n)\operatorname{Cap}(R_n)\) have the same \(L^1\) limit. Since the cell deficits are nonnegative, every cell weight converges in \(L^1\). Fine deterministic partitions establish the asserted weak convergence, jointly with \(X_n\Rightarrow B\) by Donsker and Slutsky. The total masses of \(\nu_n\) are uniformly integrable.

**Macroscopic return.** Conditional on \(\mathcal F_n\), for each \(j>n\), \(y\in R_n\),
\[
 \Pr(D(n)=j,\ S_j=y\mid\mathcal F_n)=p_{j-n}(y-S_n)e_{R_n}(y).         \tag{6}
\]
On \(K\le j/n\le U<\infty\), the periodic local CLT gives
\[
 p_{j-n}(y-S_n)=2n^{-2}\,g_{j/n-1}\bigl((y-S_n)/\sqrt n\bigr)
                  \mathbf1_{\{j-n\equiv |y-S_n|_1\ ({\rm mod}\ 2)\}}
                  +o(n^{-2}),
\]
uniformly on compact scaled spatial sets (indeed a uniform version holds over all \(y\)). Only one parity of \(j\) is allowed for each \(y\); its mesh is \(2/n\), canceling precisely the factor two. Summing (6) on this compact clock interval, multiplying by \(\log n\), and using \(\nu_n\) now gives the right-hand integral of (5) with upper limit \(U\). For details on uniformity, first restrict \(X_n\) to a compact set of continuous paths. The integrands indexed by these paths and by \(s\in[0,1]\) are jointly continuous on the compact clock interval, so both parity Riemann sums converge uniformly regardless of first-visit parity. The contribution of excluded paths is arbitrarily small by tightness and uniform integrability of \(\nu_n([0,1])\); the latter controls all scaled sums by (2). Also the contribution from \(j>Un\) is at most \(C\|F\|_\infty/(U-1)\) after scaling, again by (2) and the bounded expected normalized capacity. Let \(U\to\infty\). A threshold tending to \(K\) gives the same conclusion by squeezing on compact time intervals, as the limiting measure gives no mass to a time slice. Brownian convolution gives \(E g_{u-1}(B_s-B_1)=g_{u-s}(0)=4/[\pi^2(u-s)^2]\). Since \(c_*4/\pi^2=1/2\), integrating first in \(u\) and then \(s\) gives \(\tfrac12\log(K/(K-1))\), proving the first formula in (4), and integrating out \(B\) proves the stated joint density.

**Far return.** Put \(h=m-n\), so \(h/n\to\infty\). The same periodic local CLT implies
\[
 h\sum_{\ell\ge h}p_\ell(z)\ \longrightarrow\ 4/\pi^2
 \quad\text{uniformly when } |z|=o(\sqrt h),
\]
and the left side is always bounded by a constant. For example, split at \(U h\), use the Gaussian expansion uniformly on \([h,Uh]\) with its one parity, and then bound the remaining tail by \(C/U\). The range displacement \(\max_{y\in R_n}|y-S_n|/\sqrt h\) tends to zero in probability by ordinary tightness at scale \(\sqrt n\). Uniform integrability of \(\nu_n([0,1])\) therefore permits replacing \(h\sum_{\ell\ge h}p_\ell(y-S_n)\) by \(4/\pi^2\) in the expectation weighted by \(\nu_n\), simultaneously for all range vertices in this probabilistic sense. Equation (2) then gives the second formula in (4).
