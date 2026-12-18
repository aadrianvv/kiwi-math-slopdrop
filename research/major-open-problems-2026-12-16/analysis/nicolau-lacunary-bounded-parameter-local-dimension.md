# Locally full-dimensional exceptional bases for bounded lacunary sums

Research companion, 18 December 2026.

**Theorem.** Let \(\Phi:\mathbb T\to\mathbb R^d\) be a centered Lipschitz periodic map, let \(x\ne0\), and let \(I\subset(1,\infty)\) be any nonempty open interval. Then
\[
\dim_{\mathrm H}\left\{\lambda\in I:\ 
      \sup_{N\ge1}\left|\sum_{j=1}^N \Phi(x\lambda^j)\right|<\infty\right\}=1.
\tag{1}
\]
Transcendental bases alone give dimension one. If \(\Phi\) is not identically zero this set nevertheless has Lebesgue measure zero, by the classical quantitative Koksma theorem for a fixed nonzero multiplier (see the prior paragraph). Thus this is a simultaneous result for any finite family of centered Lipschitz observables at every fixed \(x\), on **every local base interval**, not merely on unbounded tails. Unlike the [large-base companion](nicolau-lacunary-bounded-parameter-full-dimension.md), the bound on the sums here is allowed to depend on the compact construction and the base interval.

Write \(V=\operatorname{span}\Phi(\mathbb T)\); the zero map is trivial. Fix \(0<\eta<1/4\), and fix \(\lambda_0\in I\) with no positive integer power rational (the excluded set is countable). Our parameter cylinders have \(P_n\)-image of length \(\eta\), where \(P_n(\lambda)=|x|\lambda^n\). Work on a bounded window with lower bound \(A_*>1\), to be shrunk around \(\lambda_0\). For every cylinder the oscillation of the preceding vector sum, or of any sub-block ending at its level, is bounded by
\[
D=\operatorname{Lip}(\Phi)\,\eta\, A_*/(A_*-1).
\tag{2}
\]
In fact \(\sum_{i=1}^{n}|P_i'|/|P_n'|\le\sum_{i=0}^{\infty}A_*^{-i}\), and integrating in \(P_n\)-coordinate proves (2). Negative \(x\) simply reverses the phases.

## 1. Uniform linearized fluctuations, with arbitrary phases

On the fixed coordinate interval \(s\in[-\eta/2,\eta/2]\) with normalized Lebesgue measure, given arbitrary real phases \(\beta_1,\ldots,\beta_q\), put
\[
T_q(s)=\sum_{j=1}^q\Phi(\beta_j\pm\lambda_0^j s).
\]
There are constants \(c,C>0\) for which, uniformly over the phases, the sign and unit \(v\in V\), for sufficiently large \(q\),
\[
|E(v\cdot T_q)|\le C,\qquad E(v\cdot T_q)^2\ge c q,\qquad
E|T_q|^4\le Cq^2.
\tag{3}
\]
Here Lipschitzness implies \(\sum_{k\ne0}(1+\log(2+|k|))\|c_k\|<\infty\) for the vector Fourier coefficients, by Cauchy–Schwarz and \(\sum k^2\|c_k\|^2<\infty\). All the Fourier sums used below are absolutely convergent.

For the mean, each nonzero frequency integral is \(O(\eta^{-1}|k|^{-1}\lambda_0^{-j})\), proving the first assertion. For a finite frequency cutoff \(J\), the second moment is
\[
q\sum_{0<|k|\le J}|v\cdot c_k|^2+O_{\Phi,J,\lambda_0,\eta}(1)
\]
uniformly in the phases. Indeed the frequencies \(k\lambda_0^j\) are distinct except for identical \(k,j\). For a large index gap the largest frequency dominates and the other-pair integrals sum as \(O(\sum_j j\lambda_0^{-j})\). With bounded gap \(a=j-i\ge0\), the finitely many nonzero differences \(k\lambda_0^a-l\) have positive minimum modulus, giving a summable \(O(\lambda_0^{-i})\) bound for each. As \(v\) varies in the unit sphere of \(V\), \(\int (v\cdot\Phi)^2\) has a strictly positive minimum: a zero would imply that \(v\) is orthogonal to the entire image by continuity.

To justify removal of the cutoff and the fourth bound, for any nonzero integer \(k\) and arbitrary scalar phases \(|\varepsilon_j|=1\),
\[
E\left|\sum_{j=1}^q\varepsilon_j e^{2\pi i k\lambda_0^j s}\right|^4
\le C_{\lambda_0,\eta} q^2. \tag{4}
\]
Majorize the indicator of the coordinate interval by a constant times \((\sin(\pi s/\eta)/(\pi s/\eta))^2\), which has bounded Fourier transform supported in \([-1/\eta,1/\eta]\). Expansion reduces (4) to counting signed quadruples with \(|\sum_{r=1}^4 \epsilon_r\lambda_0^{j_r}|\le 1/\eta\), with two plus and two minus signs; enlarging to this tolerance from \(1/(|k|\eta)\) is harmless. Sort \(j_1\ge j_2\ge j_3\ge j_4\). For \(j_1\) above a fixed threshold, the top two must have bounded lag since otherwise the top term dominates the other three. If they cancel exactly, the remaining two must cancel at one equal index, or else have bounded largest index (different indices of opposite sign differ by at least \((1-\lambda_0^{-1})\lambda_0^{j_3}\)). This gives \(O(q^2)\) quadruples. If the top pair does not cancel, its normalized nonzero sum has a positive minimum over its finitely many possible lags and signs, so \(j_3\) is at bounded lag from \(j_1\). If the top triple cancels, \(j_4\) is bounded by the tolerance; otherwise the same finite-minimum argument forces \(j_4\) into bounded lag. Both cases give \(O(q)\) possibilities. The initially bounded top index gives a fixed finite count. This proves (4), with constants independent of \(k\) and the phases.

Minkowski and (4) bound the omitted Fourier tail in \(L^2\) by \(C\sqrt q\sum_{|k|>J}\|c_k\|\). Choose \(J\) sufficiently large using the strictly positive variance minimum, and then \(q\) large, to get the second assertion of (3). Applying (4) to each component via Minkowski also proves the vector fourth-moment bound.

As a consequence, for some constants \(\delta,B>0\) and all sufficiently large \(q\), **for each unit \(v\) and every choice of the phases** there is \(s\) with
\[
v\cdot T_q(s)\le-\delta\sqrt q,\qquad |T_q(s)|\le B\sqrt q.
\tag{5}
\]
To see this, \(Z=v\cdot T_q/\sqrt q\) has mean tending to zero uniformly, second moment bounded below and fourth moment bounded above. Hölder interpolation gives a positive lower bound on \(E|Z|\), hence on \(E Z_-\). Then \(E Z_-\le\delta+\|Z\|_2\Pr(Z<-\delta)^{1/2}\) gives a fixed positive lower bound for the negative event at small fixed \(\delta\). Choose \(B\) so that the vector fourth-moment bound makes the discarded large-vector event strictly smaller than that lower bound.

## 2. A fixed-length correction block in any chosen neighborhood

Choose a fixed sufficiently large integer \(q\) so that \(D\le\delta\sqrt q/8\). In a \(P_n\)-coordinate interval of width \(\eta\), with \(s=P_n(\lambda)\) and midpoint \(s_0\), the phases of an actual next-\(q\) block have derivatives in \(s\) equal to
\[
\operatorname{sgn}(x)(1+j/n)\lambda(s)^j \quad (1\le j\le q).
\]
For this fixed \(q\), choose a neighborhood \(W\subset I\) of \(\lambda_0\) sufficiently narrow and require \(n\) sufficiently large. Uniformly in all \(P_n\)-cylinders in \(W\), the actual next-\(q\) sum differs by at most \(\delta\sqrt q/8\) from the linearized sum with phases \(\beta_j=x\lambda(s_0)^{n+j}\) on the interval \(s-s_0\in[-\eta/2,\eta/2]\). This follows by integrating the uniform closeness of the displayed derivatives to \(\operatorname{sgn}(x)\lambda_0^j\) and applying the Lipschitz bound a fixed \(q\) times.

Take an arbitrary representative \(S_*\) of the preceding sum in the parent cylinder, and apply (5) with \(v=S_*/|S_*|\) if it is nonzero (otherwise take any unit \(v\)). The chosen witness parameter belongs to a closed level-\(n+q\) cylinder inside the parent: the parent \(P_{n+q}\)-image has length \(\ge\eta A_*^q>\eta\), so one can take any closed length-\(\eta\) subinterval containing the witness image. On this child the correction increment \(Q\) varies by at most \(D\) by (2), and thus
\[
v\cdot Q\le-a\sqrt q,\qquad |Q|\le B_1\sqrt q
\]
for fixed \(a,B_1>0\). The preceding sum \(S\) also varies by at most \(D\) from \(S_*\), so
\[
\langle S,Q\rangle\le-a\sqrt q\,|S|+(a+B_1)D\sqrt q .
\]
For fixed sufficiently large \(R=R(q,\Phi,W)\), expanding squares gives \(|S+Q|\le |S|-a\sqrt q/4\) whenever \(|S|\ge R\); for smaller \(|S|\) it is at most \(R+B_1\sqrt q=:K\). Thus each correction reduces large radius by a fixed amount and leaves the ball of radius \(K\) invariant, pointwise on the chosen cylinder. Intermediate sums within the correction can differ from the initial sum by at most \(q\|\Phi\|_\infty\). The accumulated sum may be started at the initial construction level rather than at time zero.

## 3. Many free branches and the local dimension

For any centered Lipschitz \(\Phi\), across a \(P_n\)-interval of width \(\eta\) the uniform probability in \(P_n\)-coordinate satisfies
\[
E\left|\sum_{j=1}^m\Phi(x\lambda^{n+j})\right|^2\le C_\Phi m
\tag{6}
\]
with a constant uniform in \(m,n\ge1\) and all cylinders in the bounded base windows with lower bound \(A_*\). To prove this, set \(Q_j(s)=x\lambda(s)^{n+j}\), so \(Q'_j(s)=\operatorname{sgn}(x)(1+j/n)\lambda(s)^j\) and \(Q_j''=(j/n)Q_j'/s\). For \(j>i\) and integers \(k,l\ne0\), if \(A_*^{j-i}\ge2|l|\) then \(|kQ_j'|\ge2|lQ_i'|\) and the same dominance holds for second derivatives. The first derivative of \(kQ_j+lQ_i\) is therefore monotone, of absolute value at least \(A_*^j/2\). The elementary monotone-derivative oscillatory integral bound gives a normalized integral \(O(\eta^{-1}A_*^{-j})\). For all other index pairs use the bound one; for fixed \(l\) their count is \(O_{A_*}(m(1+\log(2+|l|)))\). Diagonal terms cost \(O(m)\). Summing over the Fourier coefficients, which have the stated logarithmic weighted \(\ell^1\) bound, proves (6).

For a large \(m\), choose a nonempty closed base window \([A,U]\subset W\) with \((U/A)^m\le2\), which can be done with \(A\) fixed in \(W\) and \(U\downarrow A\). Choose the initial \(n_0\) sufficiently large that its image \(P_{n_0}([A,U])\) contains an interval of length \(\eta\) and the correction lemma already applies. Start on the inverse of such an interval and take the initial accumulated sum to be zero.

For any parent of level \(n\) with \(|S|\le K\), grow \(m\) unconstrained steps. Chebyshev and (6) say that the portion of the parent in \(P_n\)-coordinate violating \(|\Delta S|\le m^{3/4}\) is \(O(m^{-1/2})\). The change to \(P_{n+m}\)-coordinate has distortion at most \((U/A)^m\le2\), by its derivative \((1+m/n)\lambda^m\). The image has length \(T\ge\eta A^m\), and contains at least \(T-2\) integer translates of \([0,\eta]\). At most \(O(m^{-1/2})T/\eta\) of those can consist entirely of bad parameters. For large \(m\), retain \(b=\lfloor\eta A^m/3\rfloor\) distinct good cylinders. Each contains a good point and hence, by (2) applied to the block increment, has \(|\Delta S|\le m^{3/4}+D\) throughout. Intermediate sums in the free block are bounded by \(K+m\|\Phi\|_\infty\).

On each good branch follow one child for each of \(O_q(m^{3/4})\) correction blocks using §2. Use the same predetermined number of corrections for every branch, enough to reduce from \(K+m^{3/4}+D\) to the ball of radius \(K\); once there, that ball is invariant. Their total time is \(r=O_{q,\Phi,W}(m^{3/4})\). This yields exactly \(b\) descendant cylinders at level \(n+m+r\) carrying the invariant. Iterate. Every final parameter has bounded sums, including the finite prefix before \(n_0\).

Distinct cylinders at construction generation \(j\), level \(n_j=n_0+j(m+r)\), have separation at least \((1-\eta)/(|x|n_j U^{n_j-1})\). Indeed at their first distinct free-block children, their images were integer-translates of length-\(\eta\) intervals in the same \(P_{n+m}\)-coordinate, at distance at least \(1-\eta\). The later corrections only shrink the intervals; the derivative upper bound at any earlier split is at most \(|x|n_j U^{n_j-1}\). Equal mass \(b^{-j}\) on the generation-\(j\) cylinders then gives a Frostman bound, as in the large-base note (an interval shorter than the generation-\(j-1\) separation meets at most two of those cylinders). The dimension is at least
\[
\frac{\log b}{(m+r)\log U}.
\]
Letting \(m\to\infty\) with \(U/A\to1\) proves (1) in the original arbitrary interval. Algebraic bases are countable and their removal leaves the dimension unchanged.

## 4. Provenance and scope

The parameterwise zero-measure direction is already substantially strengthened by [Christoph Aistleitner, *Quantitative uniform distribution results for geometric progressions*, Lemma 17](https://arxiv.org/abs/1210.4215): for each fixed multiplier \(\xi>0\) and bounded-variation centered periodic scalar \(f\), the limsup of the absolute sums divided by \(\sqrt{2N\log\log N}\) on the varying-base sequence \(\xi\lambda^n\) is \(\|f\|_2\) almost everywhere. Apply it to any nonzero coordinate of \(\Phi\), replacing \(f(u)\) by \(f(-u)\) if \(x<0\). This gives zero measure of the bounded-sum set for each fixed \(x\ne0\). Our contribution is the full dimension in **every local interval**, including intervals arbitrarily close to one, despite that zero measure and for a simultaneous finite vector of observables.

The classical prescribed-phase results of [Bugeaud–Moshchevitin](https://doi.org/10.1007/s00209-011-0881-z) and [Kahane](https://doi.org/10.1016/j.crma.2013.12.014) and the earlier Pollington construction give antecedents for monotone parameter cylinders. They do not control the actual accumulated vector sums in a given local base interval. The fixed-base quantifier in [Nicolau's 2010 Oberwolfach question 6(2)](https://publications.mfo.de/bitstream/handle/mfo/3207/OWR_2010_49.pdf?isAllowed=y&sequence=1#page=60) is not claimed as a fresh solve: see Petit and Berkes/Fukuyama for its classical variance/limit-theorem ingredients. Here the point \(x\ne0\) is fixed first and the exceptional set is in the base parameter. No claim is made for countably many observables.
