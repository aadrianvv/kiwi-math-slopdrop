# Exact planar local-time maxima and thick-point counts on a fixed lattice line

**Research draft, 19 December 2026.** [Csáki–Földes–Révész, J. Theoret. Probab. 18 (2005), 687–717](https://doi.org/10.1007/s10959-005-7256-5) ask in [§5.2(1), author PDF p. 28](https://arxiv.org/pdf/math/0401233#page=28) for exact constants or a limit in their Theorem 1.1. We show that its upper bound \(1/(2\pi)\) is the almost-sure limit on every fixed lattice line. This closes the line part of that question, separate from the disk proof in the [companion](./csaki-foldes-revesz-planar-disk-maximal-local-time.md). We also obtain the line thick-point count, sharpen their Corollary 1.1 for line–disk intersections, and give the sharp value in their diagonal Cauchy-walk application.

## 1. Statements

Let \(S\) be nearest-neighbor simple symmetric random walk in \(\mathbb Z^2\) started at zero, and \(L_n(x)=\sum_{t=0}^n\mathbf1_{\{S_t=x\}}\). Let \(\ell=\{x\in\mathbb Z^2:a_1x_1+a_2x_2=b\}\) be any fixed affine line with \((a_1,a_2)\in\mathbb Z^2\setminus\{0\}\) and infinitely many lattice points (equivalently, at least one). Write \(M_\ell(n)=\max_{x\in\ell}L_n(x)\). Almost surely,
\[
 \frac{M_\ell(n)}{(\log n)^2}\longrightarrow\frac1{2\pi}.
 \tag{1}
\]
For \(0<h<1/(2\pi)\), the number \(A_{n,\ell}(h)=\#\{x\in\ell:L_n(x)\ge h(\log n)^2\}\) satisfies
\[
  \frac{\log A_{n,\ell}(h)}{\log n}\longrightarrow\frac12-\pi h
  \quad\text{a.s.}
  \tag{2}
\]
The two hold simultaneously for all fixed lattice lines and all such \(h\) by countability of lattice lines and monotonicity in \(h\). The original Theorem 1.1 uses \(b=0\) and had lower and upper constants \(1/(8\pi)\) and \(1/(2\pi)\), respectively. Fixed offsets, but not offsets growing with \(n\), are included.

For \(\ell\) through zero and \(M_\ell(n,R)=\max_{x\in\ell,\,|x|\le R}L_n(x)\), the sharp first-order limits in the original [Corollary 1.1](https://arxiv.org/pdf/math/0401233#page=5) are
\[
\begin{split}
 \frac{M_\ell(n,n^\alpha)}{(\log n)^2}&\longrightarrow\frac{2\alpha^2}\pi
     &&(0<\alpha\le1/2),\\
 \frac{M_\ell(n,\exp((\log n)^\beta))}{(\log n)^{2\beta}}&\longrightarrow\frac2\pi
     &&(1/2<\beta<1).
\end{split}
 \tag{3}
\]
At \(R_n=\exp(\sqrt{\log n})\), the exact critical values are
\[
 \liminf_n\frac{M_\ell(n,R_n)}{\log n}=\frac2\pi,\qquad
 \limsup_n\frac{M_\ell(n,R_n)}{\log n\,\log\log\log n}=\frac1\pi
 \quad\text{a.s.}
 \tag{4}
\]
The proofs of (3)–(4) reuse the established annulus estimates from the disk companion with the one-dimensional site count.

## 2. Positive probability in one spatial trial

We use [Rosen (2005), *A random walk proof of the Erdős–Taylor conjecture*, §§3–6, especially Lemma 3.1](https://arxiv.org/pdf/math/0503108#page=7) and [Lemma 3.2, equations (3.20)–(3.22)](https://arxiv.org/pdf/math/0503108#page=9). Fix a parameter \(0<a<1\). Retain exactly his radii \(r_{k,j}=e^k k^{3(k-j)}\), \(0\le j\le k\), \(K_k=16r_{k,0}\), and his candidate square \(U_k=[2r_{k,0},3r_{k,0}]^2\cap\mathbb Z^2\). The walk in this local trial starts from zero and stops at the exit from \(D(0,K_k)\). Let \(I_x\) be his indicator of a \(k\)-successful point, and let \(Q_k=\inf_{x\in U_k}\mathbb E I_x\). His estimates give \(Q_k\ge K_k^{-a-o(1)}\), \(\mathbb E I_x\le C Q_k\), and
\[
 \mathbb E[I_xI_y]\le C Q_k^2(j!)^{3a+\epsilon_j},\qquad \epsilon_j\to0,
 \tag{5}
\]
if \(x\ne y\) and \(j\le k\) is the first index at which \(D(x,r_{k,j})\) and \(D(y,r_{k,j})\) are disjoint. The disk of radius \(r_{k,0}\) from either of two centers in \(U_k\) overlaps the other, so \(j\ge1\). The event that every successful \(x\) has at least \((2a/\pi-\xi)(\log K_k)^2\) visits before this exit has probability tending to one for any fixed \(\xi>0\), by Lemma 3.1. This last assertion holds over the **entire** square, which will make it uniform over its intersections with different translates of the line.

Let \(c_k=(5r_{k,0}/2,5r_{k,0}/2)\) be the center of the square and take any lattice-affine translate \(H\) of \(\ell\)'s direction at Euclidean distance at most one from \(c_k\). The set \(A=H\cap U_k\) has \(|A|\asymp_\ell K_k\) uniformly: its line segment inside the inscribed disk of the square has length at least a constant times \(K_k\), and the admissible sites are equally spaced at the fixed primitive lattice-vector length. For each fixed \(x\in A\), pairs separating at index \(j\le k\) are at distance at most \(2r_{k,j-1}\), hence their count is at most
\[
 C(1+r_{k,j-1})
 \le C K_k\, j^3(j!)^{-3}.
\]
Indeed \(k^{j-1}\ge (j-1)!\). The contribution of these ordered pairs to \(\mathbb E(\sum_{x\in A}I_x)^2\) is at most
\[
 C |A| K_k Q_k^2\,\sum_{j\ge1} j^3 (j!)^{-3(1-a)+\epsilon_j}
 \le C_{a,\ell}(|A|Q_k)^2.
\]
The sum converges since \(a<1\). Pairs not yet separated by index \(k\), including the diagonal, contribute at most \(C |A|(1+e^k)Q_k\), by the trivial one-point bound and their maximal separation \(2r_{k,k}=2e^k\). This is \(o((|A|Q_k)^2)\) uniformly, because \(e^k=K_k^{o(1)}\) and \(a<1\). The first moment is at least \(|A|Q_k\). Paley–Zygmund therefore gives a fixed positive probability of at least \(|A|Q_k/2\) successful points, uniformly over all these \(H\). Intersect with the all-square high-visit event, losing \(o(1)\) probability. For each fixed \(a\in(0,1)\), \(\xi>0\), and large enough \(k\), the trial thus has probability at least \(p_{a,\ell}>0\) of finding at least \(K_k^{1-a-\xi}\) sites on \(H\cap U_k\), each with at least
\[
                (2a/\pi-\xi)(\log K_k)^2                 \tag{6}
\]
visits within the trial. No changed annulus geometry or rotation is needed in Rosen's estimates: all test sites are in the precise square of the original lemmas.

## 3. Normal-coordinate restart within a deterministic time budget

Let \(u=(a_1,a_2)/\|(a_1,a_2)\|\) be the unit normal and \(d_0=b/\|(a_1,a_2)\|\). To start a new local trial, wait until the normal coordinate \(u\cdot S_t\) first crosses the level \(d_0-u\cdot c_k\) from its current side (zero delay if already on it). The overshoot is at most one. At the resulting trial origin \(S_T\), the relative target \(\ell-S_T\) is a lattice-affine translate and is at distance at most one from \(c_k\). The subsequent walk run until exiting \(D(S_T,K_k)\), recentered at \(S_T\), has by the strong Markov property exactly the trial law of §2 on this allowed translate. At the exit, restart by crossing the same normal level again, then begin the next trial. The trial success is measurable by its exit. Thus the probability that none of the first \(J\) (untruncated) trials succeeds is at most \((1-p_{a,\ell})^J\). This is a conditional multiplication, not an independence assertion about translations or durations.

Here is a uniform crossing-time estimate. After orienting the current side as positive, let \(Y\) denote signed normal distance to the target level, starting at \(y\ge0\). Its increments have mean zero, bound one and variance \(1/2\). For \(y>0\) and any \(D>y\), stop at \(\tau=\inf\{t:Y_t\le0\ \text{or}\ Y_t\ge D\}\). The martingales \(Y_t\) and \(Y_t^2-t/2\) yield at the exit
\[
 \Pr(Y_\tau\ge D)\le\frac{y+1}{D+1},\qquad
 \mathbb E\tau\le2\mathbb E Y_\tau^2\le C(D+1)(y+1).
\]
To justify stopping, first stop at \(n\wedge\tau\); bounded positions give \(\mathbb E\tau<\infty\), allowing both terminal identities. The bounds on each exit side use overshoots at most one. With \(D=\sqrt t\), these estimates and Markov's inequality show that the half-line crossing lasts more than \(t\) with probability at most \(C(y+1)/\sqrt t\); when \(y\ge\sqrt t\) this bound is made trivial by \(C\ge1\). It applies whether or not a crossing actually lands at the indicated real level, so no projection-parity or exactly-hitting assumption is hidden. In particular crossing times are finite almost surely.

At the first restart \(y\le |d_0|+|c_k|=O_\ell(K_k)\), since the line is fixed. At each subsequent restart, \(y\le K_k+2\), from the previous trial's start and its bounded exit overshoot. Each local trial duration has mean at most \((K_k+1)^2\), by the martingale \(|S_t-S_T|^2-(t-T)\) stopped at the exit as above. With a deterministic horizon \(N\), if any of the first \(J\) trials (including waiting times) has not completed by time \(N\), one of their \(2J\) component intervals is longer than \(t=\lfloor N/(2J)\rfloor\). The preceding conditional upper bounds and a union bound give
\[
 \Pr(\text{first \(J\) trials not completed by \(N\)})
   \le C_\ell J\big((K_k+1)/\sqrt t+(K_k+1)^2/t\big).
 \tag{7}
\]
For \(N=2^m\) choose \(J=m\) and the largest \(k\) with \(K_k\le N^{1/2-\delta}\), for any fixed \(0<\delta<1/2\). Then \(\log K_k/\log N\to1/2-\delta\) because \(\log K_{k+1}/\log K_k\to1\); (7) and the bound \((1-p_{a,\ell})^m\) are both summable in \(m\). Borel–Cantelli proves that every sufficiently large dyadic horizon contains a successful completed trial with the counts in (6). The sites in the trial are sites of the original fixed target line, and their trial counts are lower bounds for the whole-path counts.

Sending \(a\uparrow1\), \(\delta,\xi\downarrow0\) through countably many choices gives the lower bound \( (2/\pi)(1/2)^2=1/(2\pi)\) for \(M_\ell(N)/(\log N)^2\). Interpolation by monotonicity in \(N\) proves this lower bound at every horizon. To obtain the lower exponent in (2), given \(h<1/(2\pi)\) choose \(\delta>0\) small and \(a>2\pi h\) close enough to \(2\pi h\), then \(\xi>0\) small, so that \((2a/\pi-\xi)(1/2-\delta)^2>h\). This yields a count exponent at least \((1/2-\delta)(1-a-\xi)\), arbitrarily close to \(1/2-\pi h\). The strict threshold margin also bounds all intervening integer horizons below by the number of these successful sites from the **earlier** dyadic time, since the ratio of \((\log N)^2\) at successive mesh points tends to one.

## 4. Upper bounds and truncations

For completeness the matching line upper estimates need only the planar return tail \(F(N)=\Pr_0(\tau^+_0>N)\sim\pi/\log N\), with normalization derived in §4 of the disk companion. Starting at the first hit of \(x\), all the \(m-1\) needed return intervals must each be at most \(N\) to have \(L_N(x)\ge m\). These return intervals after the first hit are iid, giving
\[
           \Pr(L_N(x)\ge m)\le(1-F(N))^{m-1}.
\]
On the dyadic mesh, the whole path up to \(N\) lies eventually within radius \(N^{1/2+\eta}\) for each fixed \(\eta>0\), by the displacement maximal inequality and Borel–Cantelli. There are \(O_\ell(N^{1/2+\eta})\) sites on the line inside this deterministic ball. The expected number there with \(L_N(x)\ge h(\log N)^2\) is at most \(N^{1/2+\eta-\pi h+o(1)}\). If \(h>1/(2\pi)\), choose \(\eta\) small so this is summable over dyadic horizons and hence eventually there is no such site. If \(0<h<1/(2\pi)\), Markov's inequality at any exponent strictly greater than \(1/2+\eta-\pi h\) has summable failure probability. Countably shrink \(\eta\) and this exponent margin. For an intermediate horizon, use the next mesh horizon and a threshold coefficient slightly below \(h\) (the two mesh logarithms have ratio tending to one). This proves the upper bounds in (1)–(2).

For (3) and the lowest subsequences in (4), use (6) of the disk companion with site count \(|\ell\cap B(R)|\le C_\ell(1+R)\) instead of \(CR^2\). The exponent is now
\[
 \log R-\frac{(1-\epsilon)\pi u_0}{2\log R}+
               \frac{C_\epsilon m}{\log R}+O_\ell(1).
\]
At threshold \(u_0=(2/\pi+\delta)(\log R)^2\), the noncritical bound \(m=o((\log R)^2)\) and the critical small-origin-local-time bound \(m\le\eta(\log R)^2+O(1)\) give the same summability as there. The lower bound for all three radii follows from (1) at \(k=\lfloor R_n^{2-\zeta}\rfloor<n\): eventually the path up to \(k\) stays in \(B(R_n)\) and its line maximum is \((1/(2\pi)+o(1))(\log k)^2\). Send \(\zeta\downarrow0\) to get the coefficient \(2/\pi\) in units \((\log R_n)^2\). Finally the high critical limsup upper follows immediately from the disk theorem (or its excursion estimate with fewer sites), and the lower follows from the origin, which belongs to \(\ell\). This proves (3)–(4).

## 5. The Cauchy walk in the original §5.1

As in [Csáki–Földes–Révész §5.1](https://arxiv.org/pdf/math/0401233#page=27), on the diagonal \(\ell=\{x_1=x_2\}\) let \(\rho_k\) be the \(k\)-th positive return time to the line. The processes \(S_{t,1}+S_{t,2}\) and \(S_{t,1}-S_{t,2}\) are independent ordinary one-dimensional simple symmetric walks (their step pair is uniform on \(\{+1,-1\}^2\)). Thus \(\rho_k\) is the return clock of the second, and \((S_{\rho_k,1}+S_{\rho_k,2})/2\) is their lattice Cauchy walk, with step probabilities \(\Pr(X=0)=1-2/\pi\) and \(\Pr(X=j)=2/(\pi(4j^2-1))\) for \(j\ne0\). Its exact step law and trace identity are prior (see also [Taylor (1999)](https://doi.org/10.1239/jap/1032374456)). Their local-time maximum at \(k\) trace steps agrees with \(M_\ell(\rho_k)\) up to at most one.

The classical \(\log\rho_k/\log k\to2\) almost surely is also easy from the iid one-dimensional return lengths with tail \(\asymp t^{-1/2}\). For the upper tail of the sum at \(t=k^{2+\epsilon}\), use the probability of one term exceeding \(t\), and Markov on the sum truncated at \(t\), to get \(Ck/\sqrt t\). For the lower tail at \(t=k^{2-\epsilon}\), demand that no term exceed \(t\), with probability at most \(e^{-ck/\sqrt t}\). Sum on dyadic \(k\) and interpolate. It now follows from (1) and the trace identity that the Cauchy walk's maximal site local time at \(k\) steps divided by \((\log k)^2\) tends almost surely to \(2/\pi\), the upper end of their §5.1 bounds. [Daviaud's 2005 result](https://arxiv.org/abs/math/0310298) is for continuous Cauchy-process interval occupation, not this discrete point local time.
