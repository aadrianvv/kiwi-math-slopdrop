# The joint law of planar discovery waits at polynomial separations
Research companion to the [deterministic-time Erdős–Révész 1987 Q20](https://old.renyi.hu/~p_erdos/1987-26.pdf#page=6) Rayleigh and polynomial-tail results. Let \(S\) be simple random walk on \(\mathbb Z^2\), \(Z_t=\inf\{j\ge1:S_{t+j}\notin S[0,t]\}\), and \(L_t(y)=\sum_{s=0}^t{\bf1}_{\{S_s=y\}}\). Time indices in this manuscript are deterministic.

Fix \(k\) and for each \(n\) let \(t_1<\cdots<t_k\) be integers with \(\log t_j/\log n\to1\), and suppose \(\log(t_j-t_{j-1})/\log n\to\gamma_j\in[0,1]\) for \(j\ge2\). Put \(\gamma_1=1\), \(d(i,j)=\max_{i<q\le j}\gamma_q\) for \(i<j\), with symmetric extension and \(d(i,i)=0\), and \(C_{ij}=1-d(i,j)\). Then
\[
 \left(\frac{\pi L_{t_j}(S_{t_j})}{\log n},
             \frac{\log Z_{t_j}}{\sqrt{\log n}}\right)_{j=1}^k
 \ \Longrightarrow\ (|G_j|^2,|G_j|)_{j=1}^k,                            \tag{1}
\]
where \(G\) is a centered circular complex Gaussian with covariance \(C\), i.e. \(\mathbb E[G_i\overline{G_j}]=C_{ij}\), \(\mathbb E[G_iG_j]=0\). The covariance is positive semidefinite: it is the integral over \(h\in[0,1]\) of the matrices of the equivalence relations \(d(i,j)\le h\). At \(t_1=n,t_2=n+\lfloor n^\gamma\rfloor\), the Gaussian correlation is \(1-\gamma\). Thus subpolynomial gaps have identical limiting waits, whereas gaps of exponent 1 give independence. At intermediate powers the Rayleigh limits are genuinely dependent. No process-level tightness is asserted.

The fixed-site exponential limit is classical Erdős–Taylor. [Nándori–Shen 2016](https://arxiv.org/abs/1603.07587) study the process of local times **at the origin** over observation times \(n^t\); [Lygkonis–Zygouras 2024](https://link.springer.com/article/10.1007/s00440-024-01267-3) study local times of collisions between distinct independent walks. Neither gives the moving-endpoint covariance on a single path under a common time exponent. Targeted searches on the moving-endpoint joint law did not find (1). The geometric waiting-time problem and its prior rare-time result are credited in the Rayleigh companion.

## 1. The covered disk and the number of visits to the current endpoint
For a walk from zero let \(C_r\) be the time to cover \(B_r(0)\). We claim
\[
 \frac{L_{C_r}(0)}{(\log r)^2}\longrightarrow\frac4\pi
 \quad\text{in probability as }r\to\infty.                              \tag{2}
\]
To see this take \(a=2r,\ b=r(\log r)^3\). Start with the piece up to first exit from \(B_b\); thereafter an excursion starts at first return to the \(a\)-boundary and ends at the next exit from \(B_b\). By [Hough–Peres, *Probability Surveys* 3 (2006), Lemma 2.6 and its proof including the initial segment](https://arxiv.org/pdf/math/0409239#page=5), the number of these excursions needed for coverage divided by \((\log r)^2/\log\log r\) tends in probability to \(2/3\). In particular the coverage time lies between the ends of the deterministic \((2\mp\varepsilon)(\log r)^2/\log(b/a)\)-th excursions with probability tending to one.

The visit count to zero in one such excursion, conditional on its entrance \(x\) on the \(a\)-boundary, has mean \(G_b(x,0)=(2/\pi)\log(b/a)+O(1)\). This is the killed Green estimate from the potential kernel. Its second moment is \(G_b(x,0)(2G_b(0,0)-1)\), by splitting ordered pairs of visits and using the Markov property. It is \(O(\log r\,\log(b/a))\), uniformly at the entrance. The time between excursions makes no visits to zero. Subtract the entrance-conditional means (also the conditional means given the preceding past can be used, with the same uniform bounds). The resulting orthogonal martingale differences have total variance \(O((\log r)^3)\) up to either deterministic excursion cutoff. The initial piece has expected visit count \(O(\log r)\). Thus the local time at the two cutoffs divided by \((\log r)^2\) is \(2(2\mp\varepsilon)/\pi+o_{\mathbb P}(1)\); monotonicity and \(\varepsilon\downarrow0\) prove (2).

Now reverse the \(t\)-step past from \(S_t\). The radius covered about \(S_t\) and its local time \(L_t(S_t)\) become the origin-centered radius and local time of a walk started at zero; extend this reversed walk independently past \(t\) when using (2). For any fixed \(u>0\), put \(r=\exp((u/2)\sqrt{\log t})\). By (2), \(\pi L_{C_r}(0)/\log t\to u^2\) in probability. If \(L_t(0)>L_{C_r}(0)\) then \(C_r\le t\), and if \(L_t(0)<L_{C_r}(0)\) then \(C_r>t\). The limit law of \(\pi L_t(0)/\log t\) is continuous (the classical exponential limit, or the one-site moment computation in §2 below). Therefore coverage of this disk differs with vanishing probability from the event \(\pi L_t(S_t)/\log t>u^2\). The joint event comparison in the Rayleigh companion §2 shows that the same is true of \(\{\log Z_t>u\sqrt{\log t}\}\). A finite grid of thresholds and tightness yield
\[
 \frac{\log Z_t}{\sqrt{\log t}}-\sqrt{\frac{\pi L_t(S_t)}{\log t}}
 \longrightarrow0\quad\text{in probability}.                           \tag{3}
\]

## 2. Reverse independent pieces and use their logarithmic Green matrices
Split the path at the \(t_j\)'s, and reverse each piece about its own right endpoint \(S_{t_j}\). The reversed increment walks of lengths \(m_1=t_1,\ m_j=t_j-t_{j-1}\) are independent. In piece \(j\) the contribution to \(L_{t_i}(S_{t_i})\), for \(i\ge j\), is the visit count to the location \(z_i=S_{t_i}-S_{t_j}\) of its own reversed walk. The locations of this whole collection are measurable using only the pieces *later* than \(j\), independent of the reversed walk of piece \(j\). Counts at duplicate boundaries differ from the desired counts by at most \(k\) per coordinate, immaterial after division by \(\log n\).

For each pair \(i,i'\) used in this piece,
\[
 \frac{\log(|z_i-z_{i'}|\vee1)}{\log n}\longrightarrow d(i,i')/2
 \quad\text{in probability}.                                           \tag{4}
\]
Indeed the displacement is that of a walk of length \(n^{d(i,i')+o(1)}\); the upper bound follows from its second moment, the lower one from the pointwise heat-kernel upper bound \(p_s(x)\le C/(s+1)\) summed over a smaller ball. If \(d=0\) only the upper bound is needed. The same assertions hold for deterministic shifts satisfying (4).

Here is the normalized Green limit for fixed deterministic locations in such logarithmic annuli, uniform within annuli whose logarithmic widths go to zero:
\[
 \frac{\pi}{\log n}\sum_{s=1}^{m_j}p_s(z_i-z_{i'})
 \ \longrightarrow\ b^j_{ii'}=(\gamma_j-d(i,i'))_+.                      \tag{5}
\]
For \(d>0\), times below \(n^{d-\eta}\) give negligible mass by a bounded-increment maximal-deviation bound. The intermediate times through \(n^{d+\eta}\) contribute at most \(O(\eta\log n)\) by the local heat-kernel upper bound. Above \(n^{d+\eta}\), the displacement is \(o(\sqrt{s})\) uniformly, and the planar local CLT is \(2/(\pi s)(1+o(1))\) on the correct parity and zero on the other parity, giving (5) after \(\eta\downarrow0\). At \(d=0\) the interval \(1\le s\le n^\eta\) is the intermediate one. This includes coincident target positions, which still may have distinct coordinate indices. Replacing \(m_j\) by \(m_j/h\) for any fixed \(h>0\) gives the same limit when \(\gamma_j>0\); when \(\gamma_j=0\) all the normalized visit counts vanish by the \(C/(s+1)\) bound. All heat-kernel statements here are for simple random walk; see [Lawler–Limic, *Random Walk: A Modern Introduction*, §§2.1, 4.4](https://www.math.uchicago.edu/~lawler/srwbook.pdf).

Set \(B^j=(b^j_{ii'})_{i,i'\ge j}\) and write \(D_j\) for the diagonal matrix of Laplace variables \(u_i\), \(i\ge j\). The limiting moment generating function of the \(\pi/\log n\) normalized contributions from piece \(j\), conditional on its later locations at scales (4), is
\[
 M_j=e_j^\top(I-B^jD_j)^{-1}{\bf1}.                                     \tag{6}
\]
For details, expand the \(h\)-th moment of their linear combination and order the \(h\) visit times. For strict orders, each fixed labelled sequence contributes a product of transition probabilities on positive time increments with sum at most \(m_j\). Its sum is bounded above by the product of truncated Green sums through \(m_j\), and below by the product through \(\lfloor m_j/h\rfloor\). Divide by \((\log n/\pi)^h\) and use (5); the first target is reached from \(z_j=0\). Terms with equal times have at most \(h-1\) nontrivial Green factors and vanish after normalization. The \(h!\) orders cancel the exponential-series factor \(1/h!\), giving the degree-\(h\) term \(e_j^\top(B^jD_j)^h{\bf1}\). Negative \(u_i\) follow by multilinearity. For all deterministic target vectors, the nonnegative moment obtained by replacing \(u_i\) by \(|u_i|\) is at most \(h!(C k\max|u_i|)^h\), by allowing nondecreasing times and using the uniform bound on the Green sum including time zero. Hence the exponential series converges uniformly in a fixed neighborhood of zero.

To compose the pieces, first integrate piece 1 given all its later pieces, then piece 2, and so forth. On the high-probability logarithmic annuli in (4), the conditional transform tends uniformly to the deterministic (6). The exceptional location configurations do not contribute: the conditional exponential-moment bound just obtained is uniform in locations, and Hölder gives uniform integrability of the product of the later exponential weights, after reducing the fixed neighborhood of zero. It follows that the transform of the full vector of normalized \(L_{t_i}(S_{t_i})\)'s converges to \(\prod_j M_j\).

## 3. The determinant telescopes
We prove \(\prod_j M_j=1/\det(I-C D_1)\). The same claim holds with initial height \(H\) in place of 1 and with all gap exponents at most \(H\), with \(C_{ik}=H-d(i,k)\) and \(\gamma_1=H\); induct on the number of indices. For one index this is the geometric series. In the first factor \(M_1\), use Cramer's rule, replacing the first column by \({\bf1}\), and then subtract the first row from all other rows. Its numerator is
\[
 \det\left(I-\big(C_{ik}-C_{1k}\big)_{i,k\ge2}D_2\right),
\]
and its denominator is \(\det(I-C D_1)\).

In the suffix \(2,\ldots,k\) put a break before each new running-record gap \(\gamma_j\), including ties (always start at 2). In the block beginning at \(j\) let \(h=\gamma_j\). For any column \(k\) in this block \(d(1,k)=h\). For a row strictly in an earlier block \(d(i,k)=h\), so the corresponding off-block entry \(C_{ik}-C_{1k}\) is zero. Within the block the entries are \(h-d(i,k)\). The numerator therefore factors over the diagonal blocks. For each piece index \(i\) in a block, its Green matrix \(B^i\) has zero couplings between the remainder of that block and every later block, since the first gap to a later block is at least \(h\ge\gamma_i\). The first row used in (6) only sees its own block. The product of its block's factors is accordingly the inverse determinant of that block by induction, with initial height \(h\). This cancels the numerator. Singleton zero-height blocks give the factor 1. This proves the claimed transform.

For a centered circular complex Gaussian with covariance \(C\), the transform of its squared moduli is \(\det(I-C D_1)^{-1}\), by the complex Gaussian integral or unitary diagonalization (including singular \(C\) by a Gaussian representation). This identifies the joint limit uniquely. Applying (3) at finitely many observation times, and using \(\log t_j/\log n\to1\), completes (1).