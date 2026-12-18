# Sharp worst-case projection order in Steinerberger’s residual problem

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

[Stefan Steinerberger, *Some Open Problems*, §52, pp. 50–51](https://faculty.washington.edu/steinerb/openproblems.pdf#page=51) asks whether the logarithm in the universal approximate-linear-system bound of [Approximate Solutions of Linear Systems at a Universal Rate, SIAM J. Matrix Anal. Appl. 44 (2023), arXiv:2207.03388 Theorem 1](https://arxiv.org/pdf/2207.03388#page=2) is necessary. (In one older list it is §57.) The logarithm is not necessary, as also follows from [Dereziński–Dong, June 2026, Corollary 3.2](https://arxiv.org/html/2606.29593v1#S3.SS1), which proves the stronger iid last-iterate bound. Here the classical maximum-distance rule gives the log-free upper directly, and the main result is a matching lower order \(n/\varepsilon^2\) on square systems **even when the entire row sequence is chosen optimally in advance**. The randomized hitting estimate below uses the exact one-step identity in Steinerberger's Lemma 1, not a new convergence mechanism.

Let \(A\) be any nonzero real \(m\times n\) matrix, let \(Ax=b\) be consistent, and start at \(y_0\). All norms of vectors are Euclidean. Set \(D=\|y_0-x\|\), \(s(A)=\|A\|_F^2/\|A\|_{\mathrm{op}}^2\), and \(0<\varepsilon<1\). Use only orthogonal projections onto *individual original affine equation hyperplanes*, without relaxation, linear combinations of iterates, or auxiliary equations. Discard zero rows since consistency makes them trivial.

**Results.**
* A sequence of at most \(\lceil s(A)/\varepsilon^2\rceil-1\) such projections reaches \(\|Ay-b\|\le\varepsilon\|A\|_{\mathrm{op}}D\), with \(\|y-x\|\le D\). The classical maximum-distance rule produces such an iterate.
* Under independent randomized Kaczmarz row draws with probabilities proportional to squared row norms, the first hitting time of the same criterion has expectation at most \(s(A)/\varepsilon^2\) and an exponential tail on that scale. There is also a log-free-in-\(\varepsilon\) fixed-confidence procedure using only \(O(\log(1/\delta))\) evaluations of the *full* residual.
* For each \(n\ge2\) and all sufficiently small \(\varepsilon\), an invertible \(n\times n\) matrix and \(b\) with \(y_0=0\) force any successful sequence to have at least \((1-O(\varepsilon^2))\lfloor n/2\rfloor/(2e\varepsilon^2)\) steps. Both the error term and the small-\(\varepsilon\) restriction are uniform in \(n\). Thus the joint order is sharp, not its absolute leading worst-case constant.

## 1. Deterministic and random projections

Write \(a_i^T\) for a row. If \(y'\) is the orthogonal projection of \(y\) onto \(a_i^T y=b_i\), the exact Pythagorean identity is
\[
 \|y'-x\|^2=\|y-x\|^2-\frac{|(Ay-b)_i|^2}{\|a_i\|^2}.
\]
Take a row maximizing the subtracted term, the square of the distance to its hyperplane. As this maximum is at least its weighted mean with weights \(\|a_i\|^2/\|A\|_F^2\), the decrease is at least \(\|Ay-b\|^2/\|A\|_F^2\). If \(D=0\), no projection is needed. Otherwise, if the first \(L=\lceil s(A)/\varepsilon^2\rceil\) iterates indexed \(0,\ldots,L-1\) all fail, their \(L\) decrements sum to strictly greater than \(L\varepsilon^2D^2/s(A)\ge D^2\), impossible. The projected error norm never increases, giving the stability. In particular, from zero all iterates have \(\|y\|\le 2\|x\|\). The same proof gives the quantitative best-iterate squared residual bound \(\|A\|_F^2D^2/L\) for any integer \(L\ge1\).

For randomized Kaczmarz the conditional expectation of the decrement is exactly this weighted mean (Steinerberger, Lemma 1). Before the hitting time \(\tau\), it is at least \(a=\varepsilon^2D^2/s(A)>0\). Summing the conditional drift for the process stopped at \(\tau\), first up to any finite horizon and then by monotone convergence, gives \(a E\tau\le D^2\). Conditional on still running at any deterministic block endpoint, the same bound applies to the remaining waiting time, with the same absolute threshold and current squared error at most \(D^2\). Markov's inequality at blocks of length \(L=\lceil2s(A)/\varepsilon^2\rceil\) yields \(\mathbb P(\tau>jL)\le2^{-j}\).

One need not know \(D\), or check the full residual at every step, to choose an iterate. In each length-\(L\) block of a single projection trajectory, draw an index \(J\) uniformly among the \(L\) *pre-update* iterates, independently of the row choices, and calculate the full residual only at that index. The conditional mean squared residual there is at most \(\|A\|_F^2D^2/L\) by telescoping the conditional identities within the block. So conditional on the past each checked iterate misses the desired threshold with probability at most \(1/2\). Output the checked iterate with least residual after \(j\) blocks; failure is at most \(2^{-j}\). Each output is one actual iterate of the original projection method. These are numbers of row projections plus the stated residual evaluations, not claims about access or arithmetic costs. For comparison, the last iterate itself already satisfies the dimension-free expected squared residual bound with constant 3 from Dereziński–Dong. The stopped bound and the exponential-confidence selection statement are direct consequences of the older one-step drift.

## 2. A lower bound valid against all orders

Let \(d=\lfloor n/2\rfloor\), choose \(0<c<1\), put \(s=\sqrt{1-c^2}\), and take \(A\) block diagonal with \(d\) copies of
\[
 B=\begin{pmatrix}1&0\\ c&s\end{pmatrix}
\]
and, when \(n\) is odd, a final block \((1)\). Set \(y_0=0\), \(x\) equal to \(d^{-1/2}(0,1)^T\) in each two-row block and zero in the extra coordinate, and \(b=Ax\). Then \(\|x\|=1\) and \(\|A\|_{\mathrm{op}}^2=1+c\). Subtracting the solution turns the row projections into orthogonal projections onto the corresponding linear lines in each error block. The initial error in each block already lies on the first line; a redundant repeat does nothing, and switching lines multiplies the length by \(c\). A vector of length \(v\) lying on either line has squared block residual \(s^2v^2\) since the other unit row has perpendicular projection of magnitude \(s\). Therefore if the \(d\) blocks have undergone \(t_1,\ldots,t_d\) effective switches after \(k\) total projections, then \(t_i\ge0\), \(\sum_i t_i\le k\), and
\[
 \frac{\|Ay_k-b\|^2}{\|A\|_{\mathrm{op}}^2}
 =\frac{1-c}{d}\sum_{i=1}^d c^{2t_i}
 \ \ge\ (1-c)c^{2k/d}.
\]
There is no greedy assumption here. In fact the optimum for a fixed \(k\) in this example is attained by alternating in each block and distributing the \(k\) switches as evenly as possible: each prescribed integer switch count is realizable, and transferring a switch from a block with at least two more switches to the smaller block decreases the sum by convexity.

Take \(1-c=e\varepsilon^2<1\). The displayed inequality at success implies
\[
  k\ \ge\ \frac{d}{-2\log(1-e\varepsilon^2)}
       = (1-O(\varepsilon^2))\frac{d}{2e\varepsilon^2}.
\]
The lower bound is condition-number-independent in meaning: it is a worst-case obstruction under the same relative residual normalization, not a claim that every ill-conditioned input is slow. Repeating rows with uniform rescaling, if desired, preserves the original hyperplanes and the normalized residual and allows arbitrary common multiple row counts.

## 3. Priority

The maximum-distance rule is classical [Agmon and Motzkin–Schoenberg (1954)](https://doi.org/10.4153/CJM-1954-038-x), and the exact weighted drift was already in the cited Steinerberger paper, which used a logarithmic distance potential instead of accumulating absolute squared decrements. The two-line cosine calculation is the classical alternating-projections mechanism; the independent-block use is what yields the lower bound for any projection order in this relative-residual problem. [Jeong–Jorgensen–Kwon–Song, arXiv:2511.07604, §2](https://arxiv.org/pdf/2511.07604v1#page=3) study cumulative squared **sampled-task** residuals via the same Pythagorean mechanism for prescribed sequences of block measurements; this is not the normalized full-system projection-complexity lower bound. The exact stronger iid upper had already been obtained by [Dereziński–Dong, arXiv:2606.29593, §3.1](https://arxiv.org/html/2606.29593v1#S3.SS1), and recovered by [Schliserman–Koren, arXiv:2610.25469, Corollary 2](https://arxiv.org/html/2610.25469v1#A1.Thmcorollary2). This was located in the expanded literature sweep. The randomized result implies log-free existence, so neither that nor the classical maximum-distance rule is claimed as new. [Yu–Diakonikolas, arXiv:2609.32034, §3](https://arxiv.org/html/2609.32034v1#S3) study the condition-dependent convergence of prescribed cyclic sweeps, not all-row-order lower bounds for a condition-number-free relative residual. The targeted search did not locate the matching all-order lower. A separate same-package note treats overrelaxed quadratic SGD in the uniform random-permutation model, not the prior iid Kaczmarz rate.
