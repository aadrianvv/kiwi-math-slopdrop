# Exact-scale growth of Khezeli's agreement-subtree algorithm

[Ali Khezeli, SIAM J. Discrete Math. (2024), arXiv:2208.05148v2, Theorems 1.1 and 3.1, Remark 3.2 and (1.4)](https://arxiv.org/pdf/2208.05148) already introduced the two-type centroid/semi-centroid algorithm for two independent uniform leaf-labeled binary trees and proved its **expectation exponent** \(\beta_K\approx0.4464\), with lower bounds at every smaller exponent and upper bounds at every larger exponent for the algorithm. We keep that algorithm and the same exponent. For either starting type \(i=1,2\), let \(L_i(m)\) be its output size, counting ordinary labels only, when there are \(m\) ordinary labels. Then
\[
          \mathbb E L_i(m)\asymp m^{\beta_K},
       \qquad \mathbb E L_i(m)^2=O(m^{2\beta_K}),                                \tag{1}
\]
and its exact-scale output is bounded away from zero in probability:
\[
      \lim_{\epsilon\downarrow0}\ \limsup_{m\to\infty}
                \mathbb P(L_i(m)\le \epsilon\, m^{\beta_K})=0.                  \tag{2}
\]
For every fixed \(0<\alpha<\beta_K\) the lower failure is polynomially small:
\[
             \mathbb P(L_i(m)<m^\alpha)=O_\alpha(m^{-b_\alpha})
                                       \quad\text{for some }b_\alpha>0.         \tag{3}
\]
Together with (1), this gives two-sided polynomial failure probabilities for the logarithmic exponent of the algorithm. In particular for the optimal MAST of two independent uniform unrooted trees, the known expectation lower bound strengthens to \(c n^{\beta_K}\), and the lower probability bound holds at the exact scale in the sense of (2) and at smaller powers in the sense of (3), by treating a common prescribed leaf as distinguished. We do not claim the optimal MAST exponent equals \(\beta_K\) or that the normalized algorithm output converges to a particular random variable. [Budzinski–Sénizergues, JEP (2024), Theorem 1](https://arxiv.org/pdf/2304.00905#page=2) already proved that the optimal upper exponent is strictly below \(1/2\).

## 1. The published tree rules and a quantitative split estimate

Use the one-mark and two-mark inputs of Khezeli §§2.1–3.1. In a one-mark input split at its centroid; in an equal-half tie choose the centroid **farther** from the mark, so the half-size branch contains that mark. Sort the two unmarked-side branches by size and break a size tie by an independent fair ordering, as in Khezeli. Match these three slots to like slots of the other tree. In the two-mark input split on the path from the first mark to the second, at the first branchpoint where the accumulated ordinary label mass reaches half. In terms of free counts \(l,r,o\), this means \(l<m/2,\ r\le m/2,\ o=m-l-r\ge1\). This is precisely Khezeli's semi-centroid and its tie. The two marked sides each keep their own inherited mark and the new port (type 2), and the unmarked side keeps just the new port (type 1). In the one-mark split the two unmarked-side children are type 1, the marked-side child type 2. In each slot retain the intersection of ordinary labels in the two trees, as well as the child marks, and recurse. The trivial small inputs with at most one ordinary label simply output themselves; this makes explicit the small trees with no branchpoint. No per-node arbitrary-label fallback is added to the recursion.

Conditional on the ordered branch label sets of both parent trees, all resulting constituent shapes are independent uniform trees on their corresponding label sets, with the indicated marks. This is the gluing bijection in Khezeli Lemmas 2.2 and 2.5: the centroid or semi-centroid condition depends only on branch sizes, including the marked-side rule at an equal-half tie. If the unmarked sizes tie, both orders have equal probability independently of shape. Restriction to intersections depends only on those conditioned sets and preserves the conditional uniform laws by Khezeli Lemma 2.1. Thus the same conditional independence holds for the recursive input pairs. These facts are used at each stage after revealing **sets**, not shapes inside children.

Write \(a_j=4^{-j}\binom{2j}{j}\) for \(j\ge0\). For the two-mark split the probability of \((l,r,o)\) is
\[
                             \frac{a_l a_r a_{o-1}}{2o\,a_m}.                  \tag{4}
\]
For the one-mark split write \(p\le q\) for the two unmarked branch sizes and \(l\) for the ordinary size of the marked branch. For \(m\ge2\), \(p,q\ge1,\ p+q+l=m\), \(q<(m+1)/2,\ l\le(m-1)/2\). The probability is
\[
                 \frac{\xi\, m\,a_l a_{p-1}a_{q-1}}{2pq\,a_{m-1}},
           \qquad \xi=1\ (p<q),\quad \xi=\tfrac12\ (p=q).                      \tag{5}
\]
These are the two counting formulas in Khezeli with the factorials cancelled. Their limiting mass vectors are denoted \(V\) for (4) and \(U\) for (5), ordered by these slots. Thus \(V\) has density \((2\pi)^{-1}(xy)^{-1/2}z^{-3/2}\) on \(x,y<1/2,\ z=1-x-y\), and \(U\) has density \((2\pi)^{-1}(xy)^{-3/2}z^{-1/2}\) on \(x\le y<1/2,\ z=1-x-y\le1/2\), with \(z\) the marked-side mass.

Here is the quantitative estimate that is needed at the critical exponent, rather than only weak convergence. For any fixed \(s\in(0,1)\), every child fraction raised to power \(s\), on a matched pair of type \(i\), has expectation equal to the corresponding limiting single-tree moment squared with error
\[
                                   O_s(m^{-c_s}),\qquad
                                 c_s=\min(1/40,s/2).                         \tag{6}
\]
To see this first on a single tree, discard splits with some size at most \(\delta m\), where \(m^{-1}\le\delta\le1/8\). The discarded probability is \(O(\sqrt\delta)\) in both cases. In (4) a small \(o\) forces \(l,r\) to be comparable to \(m\), with \(O(o+1)\) choices at each \(o\); use \(a_j\asymp(j+1)^{-1/2}\) to get \(C m^{-1/2}\sum_{o\le\delta m}o^{-1/2}\). A small \(l\) or \(r\) instead forces \(o\) to be comparable to \(m\); for instance the probability bound for a small \(l\) is \(C/(m\sqrt{l+1}\sqrt{r+1})\), whose sum is \(O(\sqrt\delta)\). In (5) a small \(p\) or \(q\) forces the other counts to be comparable to \(m\), with \(O(p+1)\) or \(O(q+1)\) choices, giving the same sum. A small \(l\) forces \(p,q\) comparable to \(m\), with \(O(l+1)\) choices, giving \(C m^{-3/2}\sum_{l\le\delta m}\sqrt{l+1}=O(\delta^{3/2})\). The same \(O(\sqrt\delta)\) tail holds for the limiting masses, by these bounds and Khezeli's weak split limits applied at any fixed positive cutoff (their density gives zero mass to the cutoff boundary).

On the region with all coordinates at least \(\delta\), Stirling's \(a_j=(\pi j)^{-1/2}(1+O(1/j))\) gives the displayed single-tree densities with relative error \(O((m\delta)^{-1})\) for the mesh probabilities. Midpoint, lower-endpoint or upper-endpoint Riemann sums all have absolute error \(O(m^{-1}\delta^{-6})\) there: the densities times any moment test \(x_j^s\) have bound and first derivatives \(O_s(\delta^{-6})\); \(O(m)\) grid squares straddle the finitely many cutoff, sorting and domain-boundary lines; and moving the discrete half-size bounds to their limiting half-size bounds shifts those lines by \(O(m^{-1})\). The equal-size one-mark tie line also has only \(O(m)\) grid points, so its factor \(\xi\) costs at most this error on the trimmed simplex. This proves an \(O(m^{-1/40})\) error for the single-tree moments by taking \(\delta=m^{-1/20}\). Finally, given the slot sizes \(m_j,m'_j\), their intersection \(D_j\) is hypergeometric with mean \(m_jm'_j/m\) and variance \(O(m)\), by the conditional uniform label partition in Khezeli Lemmas 2.2(ii), 2.5(ii). The Hölder estimate \(|x^s-y^s|\le |x-y|^s\) costs \(O(m^{-s/2})\) for \(D_j/m\). The two parent sizes are independent, which gives the square and proves (6).

## 2. At the critical exponent, an exact moment order

Write \(M(s)\) for the positive matrix
\[
 M(s)=
 \begin{pmatrix}
  (\mathbb E U_1^s)^2+(\mathbb E U_2^s)^2&(\mathbb E U_3^s)^2\\
  (\mathbb E V_3^s)^2&(\mathbb E V_1^s)^2+(\mathbb E V_2^s)^2
 \end{pmatrix}.
\]
Khezeli's equation (1.4) is exactly \(\rho(M(\beta_K))=1\). The Perron root is strictly decreasing: entries strictly decrease with \(s\) as all limiting fractions are in \((0,1)\), and comparing to a positive Perron vector at the smaller \(s\) gives a strict upper bound on the new root. Take positive Perron vectors \(h,h'\) for \(M(\beta_K)\) and \(M(\gamma)\), where \(\gamma=\beta_K-\zeta>0\) and \(0<\zeta<\min(c_{\beta_K},1/80)\). Write \(\mathcal T b(i,m)=\mathbb E\sum_j b(i_j,D_j)\) for the exact expected sum over children, including zero-sized children whose value is zero. For \(b_s(i,m)=h_s(i)m^s\), (6) gives
\[
             \mathcal T b_s(i,m)=\rho(M(s))\,b_s(i,m)+O(m^{s-c_s})
\]
with \(h_s\) any fixed positive Perron vector. In particular \(m^{\beta_K-c_{\beta_K}}=o(m^\gamma)\). For fixed sufficiently small \(d>0\), the functions
\[
 B_+(i,m)=h_i m^{\beta_K}-d h'_i m^\gamma,\qquad
 B_-(i,m)=h_i m^{\beta_K}+d h'_i m^\gamma
\]
are positive for every \(m\ge1\). The signs come from \(\rho(M(\gamma))>1\): \(\mathcal T B_+\le B_+\) and \(\mathcal T B_-\ge B_-\) for all sufficiently large \(m\), with strict margins at order \(m^\gamma\). The expected size of Khezeli's output is the expected sum of the child output sizes. The only possible same-size child is type 1 from type 2; type 1 always strictly shrinks for \(m\ge2\). Induct lexicographically in \(m\), type 1 before type 2, using \(m=0\) as zero and choose upper and lower constants for the finite initial range. Expected sizes there are positive for \(m\ge1\), e.g. two identical input trees with identical finite tie choices retain every ordinary label. Comparison with constant multiples of \(B_+\) and \(B_-\) proves the matching first moments in (1).

For the second moment, conditional on the child label sets the child outputs are independent. In the square recurrence, all off-diagonal terms together are \(O(m^{2\beta_K})\), by the proved first moment upper bound and the three child sizes being at most \(m\). The conditional diagonal recurrence uses \(\mathcal T\). Since \(\rho(M(2\beta_K))<1\), its positive Perron vector \(h''\) gives \(\mathcal T [h''_i m^{2\beta_K}]\le (1-\eta)h''_i m^{2\beta_K}\) for some \(\eta>0\) at large \(m\), by (6). A sufficiently large constant multiple absorbs the off-diagonal cost; the same induction proves the second moment bound. Consequently Paley–Zygmund gives constants \(c_0,p_0>0\) such that at either type and all large \(m\), \(L_i(m)\ge c_0m^{\beta_K}\) with probability at least \(p_0\).

## 3. Exact-scale tightness below, and polynomial failure below the scale

For (2), perform a fixed \(h\) generations of the original recursion. Every limiting child fraction is strictly positive a.s., so all \(3^h\) resulting sizes are at least \(\zeta_h m\) with probability as close to one as desired by taking \(\zeta_h>0\) small and then \(m\) large. This follows iteratively from (4)–(5) and hypergeometric concentration, conditionally on the previous label sets, for the finitely many nodes. Given those sets the descendant subproblems are independent. The chance none supplies \(c_0(\zeta_h m)^{\beta_K}\) ordinary labels is at most \((1-p_0)^{3^h}\). Taking \(h\) large, then the threshold in (2) small, proves (2). The upper tightness follows from (1).

For the polynomial improvement start at type 1. At each visited type 1 split, continue along the matched **larger unmarked-side** child, which is again type 1. In each individual tree this slot has size at least \(m/4\), because the marked side has at most half the total leaves and the unmarked sides are sorted. Thus its intersection in the two trees has conditional mean at least \(m/16\) given the sizes. Hypergeometric concentration gives probability at most \(C e^{-c m}\) that the child size is below \(m/32\); for example expose the sampled subset and use the bounded differences of the conditional means under a one-element exchange. Use the independent fair tie breaks in a size tie, just as above.

At the same visit, the side child originating from the marked branch is type 2. Its size is at least \(\delta_0m\) with probability at least \(p_1>0\) uniformly for all large \(m\), by its strictly positive limiting fraction and the hypergeometric law. Given the revealed sets, Paley–Zygmund in that child yields a fixed additional success probability of returning at least \(c_0(\delta_0 m)^{\beta_K}\) labels. This argument conditions only on the already exposed sets and on earlier side-subtree outcomes. The current larger unmarked-side subtree is independent of the side subtree given the current sets. In particular one only needs a uniform conditional probability of side success at a visit; the successive side sizes and outcomes need not be unconditionally independent.

Fix \(\tau\in(\alpha/\beta_K,1)\) and follow \(\lfloor(1-\tau)\log m/(2\log 32)\rfloor\) such visits. Unless the continuing child ever shrinks by a factor more than 32, all their input sizes are at least \(m^\tau\). The first excessive shrink therefore has probability \(O((\log m)e^{-c m^\tau})\). If none of the side trials has succeeded, iteration of the uniform conditional success bound makes the probability at most \((1-p_0p_1)^{\lfloor(1-\tau)\log m/(2\log32)\rfloor}\) on paths without excessive shrink. A single success supplies at least \(c_0\delta_0^{\beta_K}m^{\tau\beta_K}>m^\alpha\) for large \(m\), and those labels are included in the algorithm's output. This proves (3) at type 1.

At type 2 first go to the common off-path (type 1) child. Fix \(\alpha_1\in(\alpha,\beta_K)\) and \(d_0\in(0,1/4)\) so small that \((1-2d_0)\alpha_1>\alpha\). By the explicit small-\(o\) estimate from (4), each off-path side contains at least \(m^{1-d_0}\) ordinary labels except with probability \(O(m^{-d_0/2})\). Given those sizes their intersection has mean at least \(m^{1-2d_0}\); the same bounded-differences estimate makes its probability of falling below half that value at most \(e^{-c m^{1-4d_0}}\). The conditional type 1 bound at \(\alpha_1\) on this child is now polynomially good in \(m\), and on success its output exceeds \(m^\alpha\). This completes (3) in both cases. The analogous upper exponent tail follows immediately from (1) and Markov's inequality.

**Priority scope.** The algorithm, split laws and value \(\beta_K\) are Khezeli's, not new constructions here. His explicit arXiv v2 theorem and remark give upper and lower bounds with an arbitrarily small exponent slack in expectation, and the published abstract reports the lower exponent; the publisher's final full text was not accessible here. Budzinski–Sénizergues also explicitly describe the Khezeli bound as being in expectation in their introduction. Focused searches located no exact-scale expectation and lower tightness for this algorithm or the polynomial high-probability bound. The new proof uses a polynomial split-rate estimate and the non-critical Perron correction to remove exponent slack, and the independent conditional subtree structure for the concentration statements.
