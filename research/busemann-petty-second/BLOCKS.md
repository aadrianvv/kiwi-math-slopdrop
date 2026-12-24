# The second Busemann–Petty problem for blocks, and a radius limit

Research draft. Proposed proof, pending independent review. Companion to [the one-block analysis](PROOF.md). The slicing inequalities used from [one block](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/da0284ecf24f032ef8fa660d3462309145ba77f8/research/sharp-cube-free-axis/PROOF.md) and [two or more blocks](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/82d7aca4ba056e757f63c5c08238e2ca05823b1f/research/sharp-cube-free-axis/BLOCKS.md) are proposed proofs, including their finite certificates.

## 1. Result

Write \(n=\sum_{i=1}^r d_i\), \(d_i\ge1\). Consider a convex body invariant under independent signed permutations inside each block, with no requirement of symmetry between blocks. Use a separate positive scaling of each block to put it in volume-one isotropic position:
\[
      X\sim{\rm Unif}(K),\qquad |K|=1,\qquad \mathbb E XX^t=L^2 I_n.
\]
The functional \({\cal B}\) is affine invariant, as shown in the one-block analysis, and \(L\) is the affine-invariant isotropic constant. The existence of the stated normalization follows because all off-diagonal covariances vanish by sign symmetry and the diagonal variances are constant inside each block.

**Radius theorem.** Let \(x=12 L^2,\ D=r+n|x-1|\). Along any sequence with \(rD=o(\sqrt n)\),
\[
                       \frac{12|X|^2-n}{\sqrt n}
                              \ \Longrightarrow\ N(0,4/5).          \tag{1}
\]
For fixed \(r\) this is precisely \(\sqrt{12}L=1+o(1/\sqrt n)\). For \(|x-1|=O(1/n)\) it allows \(r=o(n^{1/4})\), without any lower bound on block sizes. This theorem uses sharp slicing only on **one-block sections**, not on \(K\) itself.

**Minimization.** The full-ratio asymptotic
\[
             \inf_K {\cal B}(K)\sim e^{-9/20}(6/\pi)^{n/2}
 \tag{2}
\]
holds over the union of these block classes:
* \(r=1,2\), all sizes;
* \(r\ge3\), \(\min_i d_i\ge 4r e^{2(r-1)}\).

Indeed these are the classes where we invoke the cited multi-block bound \(x\le1\), and \(r=O(\log n)\) here. As in [§5 of the one-block analysis](PROOF.md), every sequence with bounded ratio to the cube then has \(1-x=O(1/n)\). Apply (1) and repeat that section's inverse-radius estimate; the cube gives the matching upper bound. This deduction does not treat arbitrary unconditional bodies.

The proof of (1) must handle correlations: even though blocks can be conditioned individually, the conditional section volumes may fluctuate. Their first-order contributions can be replaced by terms depending only on each block itself, with negligible total, by entropy identities.

## 2. Entropy accounts

Take \(r\ge2\). Write \(X_i\) for block \(i\), \(X_{-i}\) for the complementary vector. Let \(p_i,p_{-i}\) be their marginal densities and write
\[
 I_i=-\log p_i(X_i),\quad W_i=-\log p_{-i}(X_{-i}),\qquad
 h_i=\mathbb E I_i,\quad H_i=\mathbb E W_i.
\]
All entropies are finite by bounded densities on bounded sets. The total differential entropy is zero. Given \(X_{-i}\), block \(i\) is uniform in a 1-symmetric section of volume \(e^{-W_i}\), almost surely. Therefore
\[
 x_i:=\frac{12}{d_i}\mathbb E(|X_i|^2\mid X_{-i})
         \le v_i:=e^{-2W_i/d_i},\qquad \mathbb E x_i=x,             \tag{3}
\]
by the one-block inequality, with its planar base or the interval formula in the smallest dimensions.

Let \(d=d_i\). The function \(p_{-i}^{1/d}\) is concave on the support by Brunn–Minkowski. By Borell's normalized moment inequality ([Fradelizi–Li–Madiman, Theorem 3.1](https://arxiv.org/pdf/1512.01490#page=5), concave case),
\[
 \frac{d^2}{dt^2}\log\mathbb E e^{-tW_i}
       \le d^2\sum_{j=1}^{n-d} (d(1+t)+j)^{-2}\le d,\qquad t\ge0.
\]
Indeed apply concavity of \(\log\int a^p+\sum_{j=1}^{n-d}\log(p+j)\) to \(a=p_{-i}^{1/d}\) at \(p=d(1+t)\). Positive moments can be differentiated by boundedness and finite support. In particular \({\rm Var}(W_i)\le d\), and by integrating to \(2/d\),
\[
        x\le\mathbb E v_i\le \exp((2-2H_i)/d).
\]
Hence \(H_i\le1-\tfrac{d_i}2\log x\). Since \(x\to1\), the sum of the positive parts of the \(H_i\) is \(O(D)\).

The entropy chain rule and monotonicity under conditioning give
\[
    \sum_i H_i\ge0,\qquad h_i\le\sum_{j\ne i} H_j,\qquad h_i+H_i\ge0.
\]
For the middle assertion put block \(i\) first in the chain rule. In the indicated sum it occurs \(r-1\) times and each other block occurs \(r-2\) times; conditioning on all preceding blocks only lowers the summands. Similarly the first assertion counts each block \(r-1\) times. Consequently
\[
              \sum_i |H_i|=O(D),\qquad
              \sum_i |h_i|=O(rD).                                 \tag{4}
\]
Both \(I_i+W_i\) and \(\sum_i I_i\) have expected negative part at most one: integrating their negative exponentials over \(K\) gives integrals of product probability densities over a subset of the whole space. Combining with (4),
\[
    \sum_i \mathbb E|I_i+W_i|+\mathbb E\left|\sum_i I_i\right|
           =O(rD).
 \tag{5}
\]

## 3. Replacing conditional centers

Retain blocks with \(d_i\ge D\); denote their index set by \(J\). The other blocks have total size at most \(rD\). We also have
\[
                    \sum_{i\notin J}\mathbb E|I_i|=O(rD)
 \tag{6}
\]
by (5) and \(\mathbb E|W_i|\le |H_i|+\sqrt{d_i}\). For \(i\in J\), (4) bounds \(|H_i|/d_i\) by a constant, so the exponential estimate in §2 gives
\[
 d_i(\mathbb E v_i-1)\le C(1+|H_i|).
\]
Both \(v_i-x_i\) and \(R_i=d_i(v_i-1)+2W_i\) are nonnegative, the latter by the exponential tangent inequality. Thus
\[
       \sum_{i\in J}\left[d_i\mathbb E(v_i-x_i)+\mathbb E R_i\right]
                   =O(D).
 \tag{7}
\]
Two consequences are
\[
 \sum_{i\in J}\mathbb E|d_i(x_i-1)-2I_i|=O(rD),\qquad
 \sum_{i\in J}\sqrt{d_i}\,\mathbb E|x_i-1|=O(D).
 \tag{8}
\]
For the first, write the expression as \(d_i(x_i-v_i)+R_i-2(W_i+I_i)\) and use (5). For the second bound \(\sqrt{d_i}|x_i-1|\) by
\((d_i(v_i-x_i)+R_i+2|W_i|)/\sqrt{d_i}\) and sum by (4), (7) and the variance estimate. The same argument yields \(\sum_{i\in J}\sqrt{d_i}\,\mathbb E|v_i-1|=O(D)\).

## 4. Uniform second moments for the conditional limit

If \(Y\) is uniform on a 1-symmetric body in dimension \(d\), in any scale, put \(z=12\mathbb E|Y|^2/d\) and
\[
            U=\frac{12|Y|^2-dz}{\sqrt d\,z}.
\]
There is an absolute bound \(\mathbb E U^4\le C\). To see it, rescale to coordinate variance one and write \(S=|Y|^2-d\). [Klartag, Theorem 1.3](https://arxiv.org/pdf/1104.2791#page=3) gives
\({\rm Var}(F)\le4\mathbb E\sum Y_i^2|\partial_iF|^2\)
for unconditional tests: the positive orthant domain remains convex after taking the preimage under coordinate squaring by coordinate monotonicity and convexity. All coordinate eighth moments are bounded by one-dimensional log-concavity at unit variance. Apply the inequality to \(S\) and \(S^2\) to obtain
\[
 \mathbb E S^2\le C d,\qquad
 \mathbb E S^4\le C d^2+64\,\mathbb E\Big(S^2\sum_i Y_i^4\Big)
                    \le C d^2+C d(\mathbb E S^4)^{1/2},
\]
as required.

For the isotropic constant \(L_Y\) of this body, if \(d\to\infty\) and \(\sqrt d\,|1-12L_Y^2|\to0\), then \(U\Rightarrow N(0,4/5)\) by [Theorem 2](PROOF.md), after restoring volume one and centering. For fixed \(T>0\), it follows that
\[
 c(Y):=\sup_{0<|\lambda|\le T}
        \frac{|\mathbb E e^{i\lambda U}-e^{-2\lambda^2/5}|}{\lambda^2}
         \longrightarrow0 .
 \tag{9}
\]
Indeed away from zero use weak convergence and equicontinuity; at zero use exact centering, second-moment convergence by uniform integrability, and the bounded third absolute moments in Taylor's formula. Without the limiting hypotheses \(c(Y)\) is bounded absolutely by the second-moment estimate and centering.

## 5. Decoupling at the radius scale

Let \(U_i=(12|X_i|^2-d_i x_i)/(\sqrt{d_i}\,x_i)\), the variable of §4 for the conditional section. Its conditional expected absolute value is bounded. Define
\[
                 T_i=\frac{12|X_i|^2-d_i-2I_i}{\sqrt n}.
\]
Crucially, \(T_i\) is a function of \(X_i\) alone. Equations (5)–(6) and the discarded dimension bound show
\[
       (12|X|^2-n)/\sqrt n=\sum_{i\in J}T_i+o_{L^1}(1).
\]
On the other hand (8) gives
\[
             \sum_{i\in J}\mathbb E
               |T_i-\sqrt{d_i/n}\,U_i|=o(1)
 \tag{10}
\]
by conditioning for the terms \(\sqrt{d_i/n}(x_i-1)U_i\).

We verify that the conditional \(c_i\) of (9), for any fixed \(T>0\), satisfy
\[
                   \sum_{i\in J}(d_i/n)\mathbb E c_i=o(1).
 \tag{11}
\]
Sample an independent index with probabilities \(d_i/n\); it lies in \(J\) with probability tending to one and has size tending to infinity in probability, since \(r=o(n)\). The conditional section has squared isotropic constant \(x_i/(12v_i)\). On retained indices the probability of \(v_i<1/2\) under this sampling is \(O(D/\sqrt n)\) by the last estimate of §3, since \(d_i/n\le\sqrt{d_i/n}\). Otherwise the weighted mean of \(\sqrt{d_i}|1-x_i/v_i|\) is at most \(2\sum_{i\in J}d_i\mathbb E(v_i-x_i)/\sqrt n=o(1)\) by (7). Hence (9) applies in probability (it holds for every deterministic sequence satisfying the stated limits), and boundedness gives (11).

For fixed \(\xi\), (9)–(11) now give
\[
 \sum_{i\in J}\mathbb E\left|
      \mathbb E(e^{i\xi T_i}\mid X_{-i})-e^{-2\xi^2 d_i/(5n)}
                       \right|=o(1),
\]
using \(T>|\xi|\). In the characteristic function of the sum, replace one factor at a time by the corresponding constant. The product of the other factors is measurable with respect to \(X_{-i}\) and bounded by one, so the total error tends to zero. Since the retained dimension is \(n-o(n)\), this proves (1).
