# Full-bias speed monotonicity on near-regular Galton–Watson trees

**Theorem.** Let \(k\ge1000\) and \(0\le d\le k/1000\) be integers, and let the offspring law of a Galton–Watson tree be any probability supported on \(\{k,k+1,\ldots,k+d\}\), with mean \(m\). For the walk with weight \(\lambda\) towards the parent and weight \(1\) towards each child, its almost sure speed \(v(\lambda)\) is strictly decreasing on the **entire** transient range \(0\le\lambda<m\). In particular, for each \(k\ge1000\), every nonconstant law on \(\{k,k+1\}\) gives a full-bias nonconstant example. The small relative offspring-width condition is substantive; the unrestricted leafless conjecture remains open here.

**Exact source and prior.** [Lyons–Pemantle–Peres, *Unsolved Problems Concerning Random Walks on Trees* (1997), §2, Question 2.1](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=3) asks whether the speed is nonincreasing in the bias for general leafless Galton–Watson trees, distinguishing its elementary deterministic case and false multitype analogues. [Aïdékon, *Speed of the biased random walk on a Galton–Watson tree*, Theorem 1.1](https://arxiv.org/pdf/1111.4313#page=2) gives the speed formula used below. [Song–Wang–Xiang, J. Appl. Probab. 2025](https://doi.org/10.1017/jpr.2024.113) establish a low-bias interval; [Mandarapu–Kunkunuru, arXiv:2609.29894v3](https://arxiv.org/abs/2609.29894), using two-bias comparison and numerical certification, reach \(\lambda=1.755\) for the uniform \(\{2,3\}\) law but explicitly not its full range. We credit the two-bias viewpoint; the ingredient here is an annealed **uniform finite-difference** bound that does not break down as \(\lambda\uparrow m\), and its cancellation in the normalized conditional-offspring weight. We do not claim monotonicity for the uniform \(\{2,3\}\) law or for arbitrary offspring ratios. Targeted searches did not locate an exact full-bias nonconstant predecessor. This is a proposed proof, not externally refereed.

## 1. Escape probabilities and the key finite difference

Let \(N\) be the number of children, and let \(\beta^\lambda\) be the quenched escape probability from a vertex without visiting its parent. It is positive almost surely for \(0<\lambda<m\), by transience and the absence of leaves. Put \(\beta^0=1\). Given the tree, the escape recursion is
\[
 \beta^\lambda=\frac{S^\lambda}{\lambda+S^\lambda},\qquad
 S^\lambda=\sum_{i=1}^N\beta_i^\lambda .
 \tag{2}
\]
Here the subscripted variables are the respective subtree values. One obtains (2) by the first-step decomposition with retries at the vertex, or as the limit of the depth-truncated recursions with boundary escape value one. This latter construction also shows coupled monotonicity of \(\beta^\lambda\) in \(\lambda\) on the same tree and the deterministic lower bound
\[
 \beta^\lambda\ge1-\lambda/k\quad(0\le\lambda\le k),
 \tag{3}
\]
since (2) preserves the lower bound for at least \(k\) children.

For \(0\le\lambda_1<\lambda_2<m\), let \(\Delta=\lambda_2-\lambda_1\), \(g=(\beta^{\lambda_1}-\beta^{\lambda_2})/\Delta\ge0\), and \(M={\mathbb E}g\). We prove the uniform bound
\[
 M\le120/k.
 \tag{4}
\]
Denote tree-coupled values by \(\beta^1,\beta^2,S^1,S^2\) and subtree differences by \(g_i\). Subtracting (2) gives
\[
 g=\frac{S^1+\lambda_1\sum_{i=1}^N g_i}
          {(\lambda_1+S^1)(\lambda_2+S^2)} .
 \tag{5}
\]
For \(\lambda_2\le .99k\), (3) gives \(\lambda_j+S^j\ge k\). Thus (5) implies
\(M\le k^{-1}+m(\lambda_1/k^2)M\). Since \(m\le1.001k\), the coefficient is at most \(.99099\), proving (4) on that range.

Now take \(.99k\le\lambda_1<\lambda_2<m\). For a single \(\lambda\) in this range put \(B={\mathbb E}\beta^\lambda\) and \(\delta=m-\lambda\). From (2),
\[
 \delta B={\mathbb E}\frac{(S^\lambda)^2}{\lambda+S^\lambda}.
 \tag{6}
\]
As \(S^\lambda\le k+d\), Jensen's inequality gives
\[
 B\le \frac{(\lambda+k+d)\delta}{m^2}
      \le 2.002\,\delta/k<.023 .
 \tag{7}
\]
The last inequality uses \(\delta\le .011k\). On the other hand
\[
 {\mathbb E}(S^\lambda)^2
   =m{\mathbb E}[(\beta^\lambda)^2]+{\mathbb E}[N(N-1)]B^2
   \le \frac{m(k+d)}{1-m/\lambda^2}\,B^2
   \le 1.004\,m k\,B^2,
\]
where we used \((\beta^\lambda)^2\le (S^\lambda)^2/\lambda^2\). In particular (6) and the same bound imply
\[
 B/\lambda\ge \delta/(1.004\,m k),\qquad
 {\mathbb E}[(\beta^\lambda)^2]\le 2B^2 .
 \tag{8}
\]
The constants use \(m/\lambda^2\le 1.022/k\) and \(k\ge1000\).

Rewrite (5) as
\[
 \lambda_2 g=\beta^1(1-\beta^2)
                     +(1-\beta^1)(1-\beta^2)\sum_i g_i .
\]
With \(F=1-(1-\beta^1)(1-\beta^2)\) and \(\delta_j=m-\lambda_j\), taking expectations gives the exact identity
\[
 {\mathbb E}\!\left[F\sum_i g_i\right]
          =\delta_2 M+{\mathbb E}[\beta^1(1-\beta^2)] .
 \tag{9}
\]
The point is that when bounding the \(i\)-th term on the left we can **discard the \(i\)-th child from \(F\)**. Indeed \(F=1-[(1+S^1/\lambda_1)(1+S^2/\lambda_2)]^{-1}\) is increasing in both subtree sums. Given \(N\), write \(x=\sum_{j\ne i}\beta_j^1/\lambda_1\), \(y=\sum_{j\ne i}\beta_j^2/\lambda_2\); these paired sibling sums are independent of \(g_i\). For \(x,y\ge0\),
\[
 1-\frac1{(1+x)(1+y)}\ge x+y-(x+y)^2 .
\]
For \(x\), conditional on \(N\), \({\mathbb E}x=(N-1)B_1/\lambda_1\) and \({\mathbb E}x^2/{\mathbb E}x\le N B_1/\lambda_1<.024\) by (7)–(8); likewise for \(y\). Hence the conditional mean of the last display is at least \(.95({\mathbb E}x+{\mathbb E}y)\), which by (8) is at least \(.9(\delta_1+\delta_2)/m\). Summing the resulting bounds for \(F g_i\) and taking expectations yields
\[
 {\mathbb E}\!\left[F\sum_i g_i\right]\ge .9(\delta_1+\delta_2)M .
\]
Insert this in (9) and use \(0<\delta_2\le\delta_1\): \(.8\delta_1 M\le B_1\). Equation (7) now gives \(M<3/k\) uniformly in this whole critical collar. If a pair of biases straddles \(.99k\), split the difference there and average the two estimates with weights proportional to the interval lengths. This finishes (4).

## 2. Cancellation in the conditional degree weights

For a fixed \(\lambda\) use independent copies \(\beta_i=\beta_i^\lambda\), \(i\ge0\), including the independent \(\beta_0\) in Aïdékon's formula. For \(0\le j\le d\) write
\[
 D=\lambda-1+\sum_{i=0}^k\beta_i,\qquad T_j=\sum_{i=k+1}^{k+j}\beta_i,\qquad
 W={\mathbb E}\frac{\beta_0}{D},\qquad
 U_j={\mathbb E}\frac{\beta_0T_j}{D(D+T_j)}.
\]
These are unconditional expectations for specified numbers of children. Uniformly for \(0\le\lambda<m\),
\[
 k/2\le D\le D+T_j\le3k .
\]
For the lower bound when \(\lambda\le k\), (3) in fact gives \(D\ge k-\lambda/k\ge k-1\); when \(\lambda\ge k\) the bound follows from \(D\ge\lambda-1\). Therefore \(B/(3k)\le W\le2B/k\), \(U_j\le 4jB^2/k^2\) by independence of \(T_j\) and \(\beta_0\), and the degree-\((k+j)\) weight is
\[
 {\mathbb E}\frac{\beta_0}{D+T_j}=W r_j,\qquad
 r_j=1-U_j/W\in[1-2j/k,1].
 \tag{10}
\]
In particular the possibly vanishing common scale \(W\) does not affect the ratios.

We check the following quantitative estimate so that cancellation at criticality is explicit:
\[
 |r_j(\lambda_2)-r_j(\lambda_1)|\le 40000\,j\,\Delta/k^2 .
 \tag{11}
\]
Use the same independent coupled subtree pairs as before. The denominator change satisfies
\(|D^1-D^2|\le\Delta(1+\sum_{i=0}^k g_i)\), and \(T_j^1-T_j^2=\Delta\sum_{i=k+1}^{k+j}g_i\). Add and subtract the old denominator with the new numerator, using \(0\le\beta_i^2\le1\). The denominator bounds and independence of distinct subtree pairs give
\[
 |W^1-W^2|\le\Delta\left[\frac{2M}{k}
                +\frac4{k^2}(B_2+M+kB_2M)\right].
\]
For \(U_j\) the change of the numerator \(\beta_0T_j\) costs at most \(\Delta j M(B_1+B_2)\) in expectation before the denominator factor. On \(D\ge k/2,T\ge0\), the derivatives of \(1/[D(D+T)]\) in \(D,T\) are bounded in absolute value by \(16/k^3\). Multiplying the denominator change by the new numerator \(\beta_0^2 T_j^2\), where superscripts denote the bias index, gives the bound
\[
 |U_j^1-U_j^2|
 \le \Delta j\!\left[
   \frac{4M(B_1+B_2)}{k^2}
   +\frac{16}{k^3}\big(B_2^2+2B_2M+(k+j)B_2^2 M\big)\right].
\]
Indeed in the expectation containing the sum of differences, the terms from \(i=0\) and from each child's own factor in \(T_j^2\) cost at most \(2j B_2 M\); all other pairings factor and cost at most \(j(k+j)B_2^2M\). This uses only \(\beta_i^2\le1\) within a coupled pair.

Now
\[
 |U_j^1/W^1-U_j^2/W^2|
 \le |U_j^1-U_j^2|/W^1+(U_j^2/W^2)|W^1-W^2|/W^1 .
\]
Use \(W^1\ge B_1/(3k)\), \(U_j^2/W^2\le 12jB_2/k\), \(B_2\le B_1\le1\), and (4). The first term is at most \(\Delta j/k^2\) times \(2880+48(1+.24+120.12)<8800\); the second is at most \(\Delta j/k^2\) times \(36[240+4(1+.12+120)]<26100\). This proves (11) with margin even if both \(B_1,B_2\) tend to zero.

## 3. Full-bias monotonicity

Write \(p_j=\mathbb P(N=k+j)\). Since the extinction probability is zero, Aïdékon's Theorem 1.1 applies for every \(0<\lambda<m\), with critical lower bias zero. Formula (10) recasts it as
\[
 v(\lambda)=\frac{R(\lambda)-\lambda}{R(\lambda)+\lambda},
 \qquad
 R(\lambda)=k+\frac{\sum_{j=0}^d j p_j r_j(\lambda)}
                         {\sum_{j=0}^d p_j r_j(\lambda)} .
\]
The weighted means in the second term lie in \([0,d]\), and \(\sum p_j r_j\ge1/2\). Subtract their two ratios and use (11) to get
\[
 |R(\lambda_2)-R(\lambda_1)|
     \le 4d\max_j |r_j(\lambda_2)-r_j(\lambda_1)|
     \le 160000(d/k)^2\Delta\le .16\,\Delta.
\]
But \(R(\lambda_1)\ge k\) and \(0<\lambda_1<m\le1.001k\). Therefore
\(\lambda_1(R(\lambda_2)-R(\lambda_1))<R(\lambda_1)(\lambda_2-\lambda_1)\), so \(R(\lambda)/\lambda\), and hence \(v(\lambda)\), strictly decreases. At \(\lambda=0\) every step is away from the root and the speed is \(1\); at every positive bias in the stated range the displayed formula gives \(v<1\). This includes the left endpoint and completes the proof.
