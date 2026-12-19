# Sharp rank profiles for simultaneous spectral balancing and adaptive transience

Research proof, 19 December 2026. Targeted searches did not locate the exact singular-rank classification; priority remains provisional. This is a singular-rank extension, **not** a new solution of the original full-rank Peres–Popov–Sousi conjecture. That conjecture was settled by [Eldan–Nazarov–Peres, arXiv:1606.01680 (2016), Theorem 1 and Corollary 3](https://arxiv.org/pdf/1606.01680#page=2), [journal 2018](https://doi.org/10.1007/s11856-018-1652-x). Their Theorem 1 gives the full-rank integer-threshold balancing theorem. Here we determine exactly which *unequal, possibly singular* prescribed ranks force balancing for any real threshold, and exactly which ranks force transience of all adaptive walks.

## 1. Statements

Let \(0\le r_1\le\cdots\le r_\ell\le d\), and let \(t>1\) be real. Put \(m=\lceil t\rceil-1\). Every family of positive semidefinite \(d\times d\) matrices \(C_i\) of ranks \(r_i\) admits one invertible \(A\) with
\[
\operatorname{tr}(A C_i A^{\mathsf T})> t\,\lambda_{\max}(A C_i A^{\mathsf T})\quad(1\le i\le\ell)
\]
if and only if
\[
r_1>t,\qquad r_j>mj\quad(1\le j\le\ell). \tag{1}
\]
For \(t=2\), the same rank conditions characterize universal almost-sure transience of the adaptive walks: every finite family of centered laws with finite second moments and those covariance ranks, under every adapted choice of law, has \(|X_n|\to\infty\) almost surely exactly when
\[
r_1\ge3,\qquad r_j>j\quad(1\le j\le\ell). \tag{2}
\]
When (2) fails there are centered laws with those exact ranks, all finitely supported, and a position-dependent rule for which the walk returns to its starting point infinitely often almost surely. This is a universal classification by rank profile, not a necessity statement for an individual set of covariances or increment laws.

[Peres–Popov–Sousi, arXiv:1203.3459 (2012)](https://arxiv.org/abs/1203.3459) provide the strict trace criterion under a \(2+\beta\) moment (Theorem 1.3), the rank-three two-law case under the same moment (Remark 2.5), and recurrent full-rank examples using \(d\) bounded laws (Theorem 1.5). Eldan–Nazarov–Peres's Theorem 4 also *states* a quantitative full-rank late-return estimate under finite second moments. Its arXiv proof invokes Lemma 15, which assumes a \(2+\beta\) moment ([lemma and invocation in §3](https://arxiv.org/pdf/1606.01680#page=14)). Our qualitative second-moment proof below avoids that invocation; we neither claim their quantitative bound nor infer a counterexample to its statement from this issue.

## 2. The exact matrix criterion

For \(B=A^{\mathsf T}A\), the strict matrix inequality is \(B\succ0\) together with \(L_i(B)\succ0\) on \(U_i=\mathrm{ran}(C_i)\), where
\[
L_i(B)=\operatorname{tr}(BC_i)I_{U_i}
           -t\,(C_i^{1/2} B C_i^{1/2})|_{U_i}.
\]
Indeed the two positive semidefinite Gram matrices \(B^{1/2} C_i B^{1/2}\) and \(C_i^{1/2}B C_i^{1/2}\) have the same eigenvalues. On the orthogonal complement of \(U_i\) the omitted trace slack is automatically positive under (1). If the linear subspace of tuples \((B,L_1(B),\ldots,L_\ell(B))\) misses the open product positive definite cone, separation gives positive semidefinite dual matrices \(Y_0,Y_1,\ldots,Y_\ell\), not all zero, whose Frobenius pairing with the subspace vanishes. Here \(Y_i\) for \(i\ge1\) lives on \(U_i\). Equivalently
\[
Y_0+\sum_{i=1}^{\ell} C_i^{1/2}\big[\operatorname{tr}(Y_i) I_{U_i}-t Y_i\big] C_i^{1/2}=0, \tag{3}
\]
with each summand extended by zero off \(U_i\). If its bracket is positive semidefinite and \(Y_i\ne0\), its trace \((r_i-t)\operatorname{tr}Y_i\) is strictly positive by (1). If the bracket has a strictly negative eigenvalue, its number of nonpositive eigenvalues on \(U_i\) is at most \(m\): these correspond to eigenvalues of \(Y_i\) of size at least \(\operatorname{tr}(Y_i)/t\), and at least one of them is strictly larger. Congruence by \(C_i^{1/2}|_{U_i}\) preserves this inertia.

Suppose there are \(b\ge1\) summands in (3) with a negative eigenvalue. One of them has rank parameter \(r_i\ge r_b>mb\). Its positive eigenspace has dimension at least \(r_i-m>m(b-1)\). Hence it contains a nonzero vector orthogonal to the negative eigenspaces of every other indefinite summand (total dimension at most \(m(b-1)\)). On that vector the selected summand is positive and all others are nonnegative, impossible in (3). When there are no negative summands, (3) is a positive semidefinite sum with at least one nonzero entry, also impossible. This proves sufficiency.

Necessity of \(r_1>t\) follows from trace at most rank times the top eigenvalue. If \(r_j\le mj\), make the first \(j\) matrices supported on the same \(r_j\)-coordinate plane. Partition its coordinates into \(j\) blocks of size at most \(m\) (allowing empties). For matrix \(i\le j\), give its own block eigenvalues \(1\), and put eigenvalue \(\epsilon=(t-m)/(2d)>0\) on enough other coordinates in that plane to reach rank \(r_i\), zero elsewhere. This is possible since \(r_i>t>m\) in the remaining case and \(r_i\le r_j\). Given any invertible \(A\), choose a plane coordinate \(e_h\) maximizing \(M=\|Ae_h\|^2\). The matrix whose block contains that coordinate transforms to a matrix of top eigenvalue at least \(M\), and trace at most \((m+d\epsilon)M<tM\). Any remaining matrices can be chosen arbitrarily at their ranks. This proves necessity.

## 3. Qualitative second-moment trace criterion

For a finite family of centered increments \(Z_i\) with covariance \(M_i\), suppose \(\min_i\{\operatorname{tr}M_i-(2+\delta)\lambda_{\max}M_i\}>0\) for some \(\delta>0\). We construct a bounded radial supermartingale tending to zero at infinity. Reduce \(\delta\) to be at most one if necessary. Let
\[
g(s)=e^{2s}\max_i\mathbb P(|Z_i|>e^s/2).
\]
It is integrable over \(\mathbb R\) by the tail-integral formula for finite second moments. Choose nondecreasing \(w\ge1\) tending to infinity at \(+\infty\) with \(wg\) integrable, for example by adding \(1_{[s_j,\infty)}\) at increasing cutoffs with \(\int_{s_j}^\infty g\le2^{-j}\). For \(\kappa(s)=\exp(-\delta\sqrt{1+s^2})\) let \(h=\kappa+\kappa*(wg)\). It is positive, smooth and integrable, \(|h'|\le\delta h,\ |h''|\le C_\delta h\). On \([s-1,s]\) we have \(g(u)\ge e^{-2}g(s)\) by monotonicity of the tail factor, so \(h(s)\ge c_\delta w(s-1)g(s)\). In particular \(g=o(h)\) at \(+\infty\).

Take \(F(x)=\int_{\log|x|}^\infty h(s)\,ds\) at nonzero \(x\), and set \(F(0)=\int h\). At \(r=|x|>0,\ u=x/r\), the Hessian is
\[
D^2F(x)=\frac{h(\log r)}{r^2}
 \left[\left(2-\frac{h'(\log r)}{h(\log r)}\right)uu^{\mathsf T}-I\right].
\]
The averaged Hessian is at most \(-c h(\log r)/r^2\) by the margin. Third derivatives on \([r/2,3r/2]\) are bounded by \(C h(\log r)/r^3\) using the derivative bounds on \(h\) and its local comparability on the log scale. For jumps \(|Z_i|\le r/2\), the Taylor remainder is \(o(h(\log r)/r^2)\), since \(r^{-1}\mathbb E[|Z_i|^3 1_{\{|Z_i|\le r/2\}}]\to0\) by dominated convergence. Larger jumps contribute at most \(2\|F\|_\infty\mathbb P(|Z_i|>r/2)=o(h(\log r)/r^2)\). Restoring the linear and quadratic Taylor terms on that event costs \(o(h(\log r)/r^2)\) because \(r\,\mathbb E[|Z_i|1_{\{|Z_i|>r/2\}}]\le2\mathbb E[|Z_i|^2 1_{\{|Z_i|>r/2\}}]\to0\). All errors are uniform in the finite family; the full linear term has mean zero. Thus \(F\) has nonpositive drift outside a large ball for any choice of law. Cap \(F\) by its value on that ball's boundary to get a global bounded positive supermartingale.

To see unbounded limsup norm, choose a direction not orthogonal to the linear support of any \(Z_i\); there is one because the margin makes each law nontrivial. Centering and positive projected variance give a common lower bound \(p>0\) on the probability of a positive projected step exceeding some fixed \(\eta>0\). On each block of \(k\) steps, conditional on its past, the probability of all such steps is at least \(p^k\). Iterating the failure bound gives infinitely many such blocks for each fixed \(k\), hence unbounded limsup norm. The capped \(F\) converges almost surely to zero along an unbounded subsequence and therefore along the full walk. It is bounded away from zero on every bounded set, proving transience. This argument also allows history-dependent mixtures of the finite menu. Applied after the change of coordinates from the matrix criterion with \(t=2\), it proves the sufficient direction of (2).

## 4. A recurrent example at every failing rank profile

If any rank is zero, one may use that law alone and never move. If some rank is one or two, use only a symmetric coordinate walk of that rank, recurrent on the corresponding line or plane, and fill all other laws at their required ranks. Otherwise if \(r_j\le j\), put \(r=r_j\ge3\), and use just the first \(r\) laws (their ranks are all at most \(r\)). Work in the first \(r\) coordinates of \(\mathbb R^d\), assigning law \(i\) to coordinate \(i\). This law takes the symmetric \(\pm e_i\) step with total probability \(1-\epsilon_0\), and distributes total probability \(\epsilon_0\) symmetrically among \(\pm e_j\) on any chosen \(r_i-1\) other coordinate axes. It has exactly rank \(r_i\), preserves \(\mathbb Z^r\), and uses uniformly bounded increments. Fill unused laws arbitrarily. At \(x\), use an index \(i\) maximizing \(|x_i|\), breaking ties deterministically. We show recurrence for sufficiently small \(\epsilon_0\).

For a fixed small smoothing parameter \(\epsilon>0\), write \(H(x)=\sum_{j=1}^r\sqrt{x_j^2+\epsilon |x|^2}\) and \(\Phi(x)=\log H(x)\) off zero. If \(i\) maximizes \(|x_i|\), then \(H\asymp_r |x|\), and \(|H_i|\ge |x_i|/\sqrt{x_i^2+\epsilon |x|^2}\ge(1+r\epsilon)^{-1/2}\); the derivative terms all have the same sign as \(x_i\). The \(i\)-th summand of \(H_{ii}\) is
\[
(1+\epsilon)\epsilon\frac{\sum_{k\ne i}x_k^2}{(x_i^2+\epsilon |x|^2)^{3/2}}
 \le C_r \epsilon/|x|,
\]
and every other summand is at most \(\epsilon/\sqrt{x_j^2+\epsilon |x|^2}\le\sqrt\epsilon/|x|\). Thus for suitably small fixed \(\epsilon\), \(\Phi_{ii}=H_{ii}/H-H_i^2/H^2\le -c_r/|x|^2\) in that coordinate. All second derivatives are \(O_r(|x|^{-2})\) and all third derivatives \(O_r(|x|^{-3})\) for fixed \(\epsilon\), by smoothness away from zero and log homogeneity. Choosing \(\epsilon_0\) small makes the centered expected second Taylor term strictly negative of order \(|x|^{-2}\) for the chosen law; the bounded-step third remainder is \(O_r(|x|^{-3})\). Nonpositive drift outside a large ball follows.

Define \(\Phi(0)=0\) on the lattice, where \(\Phi\ge0\), and stop at first entry into that ball. The stopped nonnegative supermartingale converges almost surely. On the event of no entry, the path has unbounded limsup norm by the same uniform positive-block argument (here use the direction \((1,\ldots,1)\)); this contradicts convergence since \(\Phi(x)\to\infty\). Thus the ball is hit almost surely from any state and visited infinitely often by restarting after deterministic times. From any point in the ball, one can take the favorable sign of the currently chosen largest coordinate until reaching the origin; each such step reduces the integer \(\ell^1\) norm by one and has conditional probability at least \((1-\epsilon_0)/2\). The ball is finite, so this gives a uniform positive probability of reaching the origin in a fixed number of steps from each ball visit. Restart at ball visits separated by that number of steps. The origin is reached and revisited infinitely often almost surely. This proves the claimed sharpness for adaptive walks, rather than only failure of the trace certificate.