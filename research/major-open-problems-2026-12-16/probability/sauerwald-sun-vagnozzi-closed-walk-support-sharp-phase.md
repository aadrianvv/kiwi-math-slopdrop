# The sharp short-length phase for the support of a closed random walk

Let \(R_\ell\) count distinct vertices of a walk of length \(\ell\), including the start. A bridge from \(r\) is the walk started at \(r\) conditioned to be back at \(r\) at time \(\ell\). Use either the \(1/2\)-lazy walk or the ordinary simple random walk at even \(\ell\).

**Theorem.** For every sufficiently large \(n\) and \(1\le\ell\le n^{1/5}\) there is a connected simple graph on exactly \(n\) vertices of maximum degree 3, with a vertex \(r\), such that
\[
  \mathbb E_r[R_\ell\mid X_\ell=r]\ \le\
         C\max\!\left\{\ell^{1/5},\sqrt{\ell/\log n}\right\}.                        \tag{1}
\]
For even \(n\) the graph is 3-regular. Together with the lower bounds of McKenzie–Rasmussen–Srivastava and Sauerwald–Sun–Vagnozzi, this determines the order of the worst-case expected bridge support throughout the \(n^{1/5}\) horizon in the latter's phase diagram. The crossover is at \(\ell\asymp(\log n)^{5/3}\). Moreover for each fixed \(d\ge3\) there are simple connected \(d\)-regular finite examples with \(2k<n\) and \(\mathbb E[R_{2k}\mid X_{2k}=r]=O_d(k^{1/5})\), for arbitrarily large \(k\). In particular no exponent \(>1/5\) works on all those graphs. For \(d=2\) the answer is the usual cycle-bridge exponent \(1/2\).

**Positioning.** [McKenzie–Rasmussen–Srivastava, Open Problem 3](https://arxiv.org/pdf/2007.12819#page=19) asks for an exponent \(>1/5\) on fixed-degree regular graphs for \(2k<n\), including whether \(1/2\) works. Their Theorem 1.3 already gives the \(1/5\) lower bound. [Sauerwald–Sun–Vagnozzi, Theorems 3.1 and 4.1 and Figure 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.103/LIPIcs.ICALP.2023.103.pdf#page=4) give the \(\sqrt{\ell/\log n}\) lower bound and matching examples for \(\ell\ge(\log n)^{7/2}\) in the comparison horizon, but on short lengths their upper exponent is \(5/14\). They use a path attached to a binary tree and compare bridges confined to the path with bridges making many tree transitions. We use a cubic variant of that same trap, but count the tree vertices visited under its ground-state bridge. This gives the sharp localization scale, including on regular graphs. No bound beyond that paper's displayed comparison horizon and no statement about a uniformly random start are claimed. Targeted searches did not locate the sharp short-length result.

## 1. A cubic trap and its positive ground state

Fix an integer \(p\) large. Make two rails of length \(p\) in the sense that their vertices are \(j^+,j^-\), \(1\le j\le p\), with consecutive edges on each rail and a rung in every column. Attach \(1^+,1^-\) to the roots of two disjoint infinite binary trees. Cap the two right ports \(p^+,p^-\) by attaching them to \(a,b\), respectively, in a copy of \(K_4\) minus the edge \(ab\); write its other vertices \(r,c\), using \(r\) as start. This is a simple 3-regular infinite graph. The path coordinate is \(j\) on column \(j\), zero in either tree, \(p+1\) on \(a,b\), and \(p+2\) on \(r,c\).

We construct an everywhere positive eigenfunction \(f\) for the nonlazy walk, symmetric between rails and within the depth levels of either tree. Let its eigenvalue be
\(\lambda=(1+2\cos\theta)/3\) and set \(z=(3\lambda-\sqrt{9\lambda^2-8})/4\), the smaller positive root of \(3\lambda=z^{-1}+2z\). Seek \(\theta\) small. The value in column \(j\) is \(F_j\), and the value at a tree vertex at depth \(k\) is \(F_0 z^k\). The left boundary relation is \(F_1=F_0/z\) from the root equation, and the column recurrence is \(F_{j-1}+F_{j+1}=2\cos\theta\,F_j\). At the cap normalize \(F_{p+1}=f(a)=f(b)=1\). The cap equations give \(f(r)=f(c)=1/\cos\theta\) and
\[
                      F_p=1+2\cos\theta-2/\cos\theta .
\]
Thus backwards from the cap \(F_{p+1-k}=\cos(k\theta)+b(\theta)\sin(k\theta)\), where \(b(\theta)=(1+\cos\theta-2/\cos\theta)/\sin\theta=-O(\theta)\) near zero and \(b(0)=0\). Write this as \(R(\theta)\cos(k\theta+\phi(\theta))\) with \(\phi(\theta)=\arctan(-b(\theta))=O(\theta)\), nonnegative near zero.

At \(\theta=0\) the ratio \(F_1/F_0=1<1/z=2\). Increase \(\theta\) until the first zero of \(\cos((p+1)\theta+\phi(\theta))\), at \(\theta\le \pi/(2(p+1))\); before this zero the column values are positive and at it \(F_1>0\). For \(p\) large the tree root \(z\) remains continuous with \(\lambda>2\sqrt2/3\), so the ratio crosses \(1/z\) by continuity. At a solution, writing \(\Phi=(p+1)\theta+\phi(\theta)\), the boundary relation is \(\cos\theta+\tan\Phi\,\sin\theta=1/z\). It follows that \(\tan\Phi\asymp1/\theta\), \(\Phi=\pi/2-O(\theta)\), and \(\theta\asymp p^{-1}\). In particular
\[
 F_0\asymp p^{-1},\quad F_j\asymp1\ (p/2-1\le j\le p),\quad
 \sum_x f(x)^2\asymp p,\quad
          z=\tfrac12+O(p^{-2}),\quad 1-\lambda\asymp p^{-2}.                         \tag{2}
\]
The squared mass on the trees sums a geometric series with ratio \(2z^2<1\). We can and do take \(p\ge p_0\) so \(2z^2\le2^{-1/2}\).

Let \(P\) denote either walk on this graph, with eigenvalue \(\Lambda=\lambda\) or \((1+\lambda)/2\) on \(f\). The Doob transform \(Q(x,y)=P(x,y)f(y)/(\Lambda f(x))\) is a stochastic reversible kernel with invariant probability \(\pi(x)=f(x)^2/\sum f^2\). The \(P\)-bridge law equals the \(Q\)-bridge law exactly: the telescoping ratio over a loop is \(\Lambda^{-\ell}\). For lazy times or nonlazy even times,
\[
                 Q^\ell(r,r)\ge\pi(r),\qquad
                 P^\ell(r,r)\ge c p^{-1}\exp(-C\ell/p^2).                           \tag{3}
\]
Indeed the constant direction in reversible \(\ell^2(\pi)\) contributes \(\pi(r)\) to the diagonal; the other eigenvalues to an even power are nonnegative. For lazy \(P\), \(Q(x,x)\ge 1/2\), so the same holds at all times.

## 2. A uniform bridge occupation bound

We claim that for every tree vertex \(w\) and every \(k\ge0\),
\[
                                 Q^k(w,r)\le C/p.                                  \tag{4}
\]
First recall a short proof of the elementary uniform heat-kernel upper bound \(P^k(x,y)\le C/\sqrt{k+1}\) on this infinite bounded-degree regular graph. A simple path from a maximizer of \(|g|\) to outside its finite support, telescoping \(g^2\) and applying Cauchy–Schwarz, gives \(\|g\|_\infty^2\le C\sqrt{\mathcal E(g)}\|g\|_2\), with \(\mathcal E\) the edge energy. Combine with \(\|g\|_2^2\le\|g\|_\infty\|g\|_1\) to get the one-dimensional Nash inequality \(\|g\|_2^6\le C\mathcal E(g)\|g\|_1^4\). For the lazy walk \(P_L\), \(u_j=\|P_L^j\mathbf1_x\|_2^2\) then satisfies \(u_j-u_{j+1}\ge c u_j^3\), because \(I-P_L^2\ge I-P_L\) and the mass is one. Hence \(u_j\le C/\sqrt{j+1}\), which gives the diagonal bound. For the nonlazy walk, \(P_0^{2j}(x,x)\le 2P_L^{2j}(x,x)\): the lazy binomial mixture has probability \(1/2\) of an even step count, and nonlazy even diagonals are nonincreasing by spectral calculus. Splitting the time and using Cauchy–Schwarz gives the stated off-diagonal supremum for either walk.

Any path from a tree to \(r\) hits one of the two vertices \(x_*\) in column \(\lfloor p/2\rfloor\), so by the strong Markov property it suffices to bound \(Q^k(x_*,r)\) uniformly. For \(k\le p^2\) we use the more precise **path-coordinate** estimate
\[
                          P^k(x_*,r)\le C(k+1)^{-1/2}e^{-cp^2/(k+1)}.               \tag{5}
\]
In the midpoint of the ladder, until moving by \(p/5\) in the coordinate, its changes are centered nearest-neighbor steps with holding. Thus that exit before \(k\) has probability at most \(C e^{-cp^2/(k+1)}\) by the one-dimensional exponential maximal bound. Starting at \(r\), use distance from the cap's maximal coordinate \(p+2\), stopping when it first reaches \(p/5\). Until then the increments in the ladder are again symmetric with holding. At cap distance one they have inward bias, and at distance zero they reflect with holding. Consequently \(\cosh(s\,\text{distance})\) increases in conditional expectation by a factor at most \(\cosh s\) per step, also for the lazy walk. The exponential maximal bound from this supermartingale, with \(\cosh s\le e^{s^2/2}\), gives the same cap-to-middle displacement estimate. Split the kernel at half-time and split intermediate vertices at column \(3p/4\). In the upper part use the midpoint displacement bound and the heat-kernel supremum for the other factor; in the lower part use the cap displacement bound by symmetry and the other kernel supremum. This proves (5). By (2), multiplication by \(\Lambda^{-k} f(r)/f(x_*)\) costs a constant for \(k\le p^2\); the right side is at most \(C/p\). For \(k>p^2\), split the \(Q\)-kernel and apply reversible Cauchy–Schwarz to its two even diagonals. Each even diagonal is nonincreasing, and at even time comparable to \(p^2\) is at most \(C/p\) by the untwisted diagonal bound and \(\Lambda^{-O(p^2)}=O(1)\). The ratio \(\pi(r)/\pi(x_*)\) is bounded by (2). This proves (4).

The expected occupation of a tree vertex \(w\) in the bridge is thus at most \(C(\ell+1)\pi(w)\). Indeed its probability at time \(j\) is
\[
       \frac{Q^j(r,w)Q^{\ell-j}(w,r)}{Q^\ell(r,r)}
       =\frac{\pi(w)}{\pi(r)Q^\ell(r,r)}Q^j(w,r)Q^{\ell-j}(w,r)
       \le C\pi(w)
\]
by (3), (4), and \(\pi(r)\asymp p^{-1}\). At depth \(k\) the mass of one vertex is at most \(Cp^{-3}z^{2k}\), and there are \(2^{k+1}\) such vertices. Contribution to the expected distinct count on both trees is at most
\[
                      \sum_{k\ge0}2^{k+1}\min\{1,C(\ell+1)p^{-3}z^{2k}\}.
\]
Putting \(A=(\ell+1)/p^3\), the sum is \(O(A)\) for \(A\le1\), and \(O(A^{\log 2/\log(1/z^2)})\) for \(A\ge1\) by splitting where \(Az^{2k}\) crosses one. The exponent is \(1/2+O(p^{-2})\) by (2); for \(p\ge\ell^{1/5}\) the correction factor is bounded and \(\sqrt{\ell/p^3}\le p\). Adding the \(2p+4\) rail and cap vertices bounds the whole infinite bridge support in expectation by \(C p\). Crucially this counts typical visits off the rails in the bridge, rather than estimating them by the probability of avoiding all such visits.

## 3. Finite completions, phase diagram, and degree conventions

Truncate the two trees at equal depth \(D\) and join their \(2^{D+1}\) leaves in one cycle. The result is simple and cubic, and its walk agrees with the infinite model up to first hit of depth \(D\). It may be enlarged at leaf edges without creating any entrance to the trees below depth \(D\). Explicitly, choose \(D=\lfloor\log_2 n\rfloor-4\), and
\[
              p=\left\lceil K\max\{p_0,\ell^{1/5},\sqrt{\ell/D}\}\right\rceil
\]
with a fixed large \(K\). The basic graph has \(2^{D+2}+2p+2<n\) vertices for all sufficiently large \(n\) in the stated time regime. At even \(n\), fill the remaining even count by a connected simple cubic graph (e.g. a prism for any sufficiently large even count), deleting a nonbridge edge in it and one edge of the leaf cycle and cross-joining the four exposed endpoints by two edges. Connectedness and degrees are restored, and all access to the padding is through original leaves. At odd \(n\), perform this at \(n-1\) and subdivide one surviving leaf-cycle edge. All sizes are now exact, and in the odd case maximum degree still at most three.

The **infinite** bridge probability of ever reaching depth \(D\) is at most \(C(\ell+1)p^{-3}(2z^2)^D=o(1)\) uniformly for \(\ell\le n^{1/5}\), by the occupation bound at that depth. The **finite** return probability is thus at least half the infinite one, since paths not reaching depth \(D\) have exactly the same weights. This also bounds the finite bridge's expected range contribution from paths not reaching depth \(D\) by \(2Cp\).

For the remaining finite bridge paths, after first reaching depth \(D\) a return to the cap requires a downward trial from a leaf to depth \(D-1\) that hits depth zero before reaching depth \(D\) again. The padding and leaf cycle cannot provide a shortcut. Within one tree and at the intermediate levels, the radial walk goes toward the root with probability \(1/3\) after removing holdings, so gambler's ruin bounds the success of each trial by \(C2^{-D}\). There are at most \(\ell\) trials; the strong Markov property gives unconditional probability at most \(C\ell\,2^{-D}\) of hitting depth \(D\) and then returning to \(r\) by \(\ell\). Divide by the finite return lower bound from (3) and multiply by the trivial maximum range \(\ell+1\). The extra expected range is at most
\[
                              C(\ell+1)^2p\,2^{-D} e^{C\ell/p^2}\le C'p.
\]
Indeed \(K\) ensures \(C\ell/p^2\le D(\log2)/4\), \(2^D\asymp n\), and \((\ell+1)^2 n^{-3/4}\) is bounded on the stated horizon. This proves (1).

McKenzie–Rasmussen–Srivastava, Theorem 1.3, gives the bounded-degree lower \(c\ell^{1/5}\) for even nonlazy bridges of length \(\ell<n\). For a lazy bridge the embedded move count \(L\) is binomial \(\operatorname{Bin}(\ell,1/2)\) reweighted by \(P_0^L(r,r)\). At least half the closed probability has even \(L\), since the difference between even and odd weights is the diagonal of \(((I-P_0)/2)^\ell\), a nonnegative operator. Furthermore the lazy return probability is at least \(\tfrac12((1+1/\Delta)/2)^\ell\) by one fixed back-and-forth edge on each even move count; a binomial lower tail below \(c_\Delta\ell\) is exponentially smaller for sufficiently small \(c_\Delta>0\). Hence a bounded positive fraction of lazy bridges reduce to even nonlazy bridges of length \(\ge c_\Delta\ell\), proving the same lower order. Sauerwald–Sun–Vagnozzi, Theorem 3.1, supplies \(c\sqrt{\ell/\log n}\) for both conventions on our horizon. This establishes the stated sharp worst-case phase for maximum degree three, and likewise for any fixed bound at least three. In degree two a connected regular graph is a cycle, whose ordinary bridge of length \(\ell<n\) unwraps without winding to the usual one-dimensional bridge; its range is of order \(\sqrt{\ell}\).

For fixed \(d\ge3\), take the Cartesian product of the cubic construction with \(K_{d-2}\), which is simple \(d\)-regular. In the infinite precursor use \(f\) constant on the finite fibers: its nonlazy eigenvalue becomes \((3\lambda+d-3)/d=1-\Theta_d(p^{-2})\). The same proof applies: the infinite graph is regular of fixed degree for Nash, the path and tree coordinates have only extra holding, the separating midpoint has \(2(d-2)\) vertices with the same \(f\)-value, and each depth count increases by the fixed factor \(d-2\). At the finite leaf boundary the radial gambler's ruin is unchanged after deleting holdings. Taking \(\ell\) even and for example \(D\asymp\ell^{3/5}\) with a large constant gives \(p\asymp\ell^{1/5}\) and \(\ell<n\), proving sharpness in the literal McKenzie problem for each fixed \(d\ge3\). On a regular graph the nonlazy bridge from a fixed root is uniform on the closed paths of the given length, as in their formulation.
