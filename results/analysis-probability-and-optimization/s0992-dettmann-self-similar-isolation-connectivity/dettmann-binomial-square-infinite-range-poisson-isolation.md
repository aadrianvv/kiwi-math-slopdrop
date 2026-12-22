# Poisson isolation for the binomial square with stretched-exponential range

Use the product Bernoulli measure and the two sampling models of the [finite-range binomial-square theorem](dettmann-binomial-square-hard-poisson-isolation.md). Thus each coordinate has rare-zero probability \(0<p_i\le1/2\), with reflection allowing the other convention. Suppose \(h:[0,\infty)\to[0,1]\) is nonincreasing, bounded below by \(h_0>0\) on some \([0,s_0]\), and satisfies
\[
                          h(s)\le C e^{-c s^\eta}
 \tag{1}
\]
for some \(C,c,\eta>0\). At radius \(r_n\downarrow0\) join pairs independently with probability \(h(|x-y|/r_n)\). If the expected isolate counts are bounded then, in both the mean-\(n\) Poisson and the fixed-\(n\) models,
\[
               d_{\rm TV}\bigl(\mathcal L(I_n),\operatorname{Pois}(\mathbb E I_n)\bigr)\longrightarrow0 .
 \tag{2}
\]
In particular this covers the literal soft profiles \(h(s)=e^{-s^\eta}\) of [Dettmann (2018), §§2 and 4.2–4.3](https://link.springer.com/article/10.1007/s10955-018-2059-0), for every \(\eta>0\), in his non-AU binomial square. This is different from the robust non-Poisson conclusion for the [smooth \(4xy\) corner](dettmann-soft-connections-do-not-restore-poisson-isolation.md).

Let \(D=\sum_i\log_2(1/p_i)\). When the means stay in a compact subset of \((0,\infty)\), in the all-biased case the radius obeys
\[
                n r_n^D=(\log\log n)^{1+o(1)}.
 \tag{3}
\]
More precisely the upper bound is \(O(\log\log n)\), and for each \(\epsilon\in(0,1)\) the lower bound is \(c_\epsilon(\log\log n)^{1-\epsilon}\). If some coordinate is unbiased, the two-sided order is \(n r_n^D\asymp\log n\). We do not claim a bounded-factor refinement of (3) for general infinite-range profiles. A prescribed positive mean can be achieved by radius tuning as in the finite-range proof.

**Priority.** The hard binomial-square Poisson prediction is already handled by our finite-range proof. This companion treats the principal genuinely infinite-range family of Dettmann's paper. [Penrose (2016)](https://arxiv.org/abs/1311.3897) treats uniform points, including infinite-range soft connections in his class. [Penrose (2018), Theorems 2.1 and 3.1](https://arxiv.org/abs/1507.07132) gives a very general Poisson coupling criterion, along with results under uniform comparability of degrees and connection-probability hypotheses. Here the degree profile is not uniformly comparable for the non-AU measure. We verify the Palm coupling directly, and do not claim novelty for the criterion. The essential new issue is that, at a close-by dyadic carry seam, a globally small cell may have an extremely large soft neighbor mass. The following digit construction avoids this obstruction without truncating the entire graph.

## 1. Sparse digit shielding implies a growing minimum cell intensity

Take an integer depth \(k\) and first use radius \(r=2^{-k}\). Put \(a_k=n2^{-Dk}\), \(b_i=(1-p_i)/p_i\). At scale \(r\), the cell at integer vector \(v=(v_i)\) has intensity \(a_k\prod_i b_i^{s_2(v_i)}\) by the exact cylinder mass formula; \(s_2\) is binary digit sum. Let \(A_n(x)=n\int h(|z-x|/r)\,\mu(dz)\). By (1), norm equivalence, and the bounded diameter of a scaled cell, for \(x\) in cell \(v\) we have
\[
 A_n(x)\le C_1 a_k \prod_{i=1}^d Q_{b_i}(v_i),\qquad
 Q_b(v)=\sum_{j\ge0}b^{s_2(j)} e^{-c_1|j-v|^\eta}.
 \tag{4}
\]
Indeed \(|z-x|^\eta/r^\eta\ge c_d\sum |j_i-v_i|^\eta-C_d\) for \(z\) in cell \(j\), so the sum over the finite grid is bounded by the factored sum on the whole nonnegative index set. All \(Q_b(0)\) are finite, since \(b^{s_2(j)}\) grows at most polynomially in \(j+1\).

For each \(b\ge1\) and \(\epsilon>0\) there exist distinct indices \(v(L)\in[2^L,2^{L+1})\) satisfying
\[
                           Q_b(v(L))\le C_{b,\epsilon}(\log(L+2))^\epsilon .
 \tag{5}
\]
To prove this, split the defining sum at \(2^L\), using \(s_2(2^L+u)\le 1+s_2(u)\) above it and \(s_2(j)\le L\) below it. For integer \(w\ge1\) this gives
\[
        Q_b(2^L+w)\le b\,Q_b(w)+ C_2 b^L e^{-c_2w^\eta}.
 \tag{6}
\]
Choose \(A>1/\eta\) and, for all sufficiently large \(L\), set \(v(L)=2^L+v(\ell(L))\) with \(\ell(L)=\lceil A\log_2(L+1)\rceil\le L-2\). For the finite base levels set \(v(L)=2^L\). The recursion lies in the claimed interval; its suffix \(v(\ell(L))\ge (L+1)^A\) makes the second term of (6) uniformly bounded. For large \(L\), \(b(\log(\ell(L)+2))^\epsilon\le \tfrac12(\log(L+2))^\epsilon\). Induction, increasing the constant for the base and bounded remainder, proves (5).

For large \(n\), choose the depth \(k=k(n)\) so that \(a_k\) is between \(2^{-D}a_*(\log\log n)^{1-\epsilon}\) and \(a_*(\log\log n)^{1-\epsilon}\), where \(a_*>0\) is sufficiently small and fixed. Thus \(k\sim\log_2(n)/D\). At the comparison radius \(2^{-k}\), the cells at \((v(L),0,\ldots,0)\), with \(k/2\le L\le k-2\), are distinct and in the grid, and each has intensity at least \(a_k\). By (4)–(5) their neighbor intensity is at most \(C_\epsilon a_k(\log k)^\epsilon\le \frac12\log k\), decreasing \(a_*\) if needed. The Poisson one-point formula therefore gives an expected isolate count at least \(c k a_k e^{-(\log k)/2}\to\infty\) at this radius. The same holds for fixed count by \((1-J)^{n-1}\ge e^{-2nJ}\) (choose \(a_*\) small enough to use \(\frac14\log k\) in the preceding neighbor bound). Monotonicity in the radius gives, for any sequence of bounded means,
\[
      n r_n^D\ge c_\epsilon(\log\log n)^{1-\epsilon}.
 \tag{7}
\]
Indeed the sequence must have \(r_n>2^{-k(n)}\) for all large \(n\), since a smaller radius only increases the isolate mean. Thus the same lower bound applies to \(n\) times the minimum cell mass whenever a dyadic side is chosen comparable to \(r_n\), with constants depending on the comparison.

If some \(b_i=1\), use instead every index in that coordinate, and index zero in the others. Then \(Q_1(v)\) is uniformly bounded and there are \(2^k\) cells of intensity \(a_k\) with \(A_n(x)\le Ca_k\). Taking the comparison radius where \(a_k\) is a sufficiently small fixed multiple of \(\log n\) yields a divergent mean by the same calculation, since \(2^k=n^{1/D+o(1)}\). Hence \(n r_n^D\ge c\log n\). The upper sides of (3) and of the mixed-coordinate statement follow exactly as in §1 of the finite-range proof: each small cell contributes at most \(C e^{-c n\mu(C)}\), since points in it are possible neighbors of one another with intensity factor at least \(h_0\). Summing by total binary digit sum when all \(b_i>1\) gives \(a_k=O(\log k)\); otherwise summing over all cells gives \(a_k=O(k)\). These bounds require the mean bounded away from zero. Together with (7) (or its unbiased-coordinate version) they imply \(k\asymp\log n\) for a grid side comparable to \(r_n\), and give the claimed scales.

## 2. Palm comparison without deleting all long-range edges

For the Poisson sample write \(a_x=A_n(x)\), \(h_x(z)=h(|x-z|/r_n)\) and \(B(x,y)=n\int h_x(z)h_y(z)\,\mu(dz)\). To realize the graph conditioned on an added point \(x\) being isolated, delete every original vertex \(y\) independently with probability \(h_x(y)\), add \(x\) with no edges, and keep the original edge marks among the retained vertices. The neighbor and non-neighbor Poisson splittings are independent; conditional absence of neighbors of \(x\) therefore gives exactly this retained process and edge law. Let \(I^x\) count its isolates *apart from \(x\)*. Removed isolates and retained vertices that become isolated bound the discrepancy, giving
\[
 \mathbb E|I_n-I^x|
 \le \int n\mu(dy)\left[
    h_x(y)e^{-a_y}+(1-h_x(y))e^{-a_y}(e^{B(x,y)}-1)
 \right].
 \tag{8}
\]
The two terms follow by a single-point Palm calculation at \(y\): if retained, the isolation probability increases from \(e^{-a_y}\) to \(e^{-a_y+B(x,y)}\) as neighbors are thinned. The Poisson Stein bound for (2) is at most \(\int n e^{-a_x}\mathbb E|I_n-I^x|\,\mu(dx)\). For example, the Campbell formula applied to the standard Stein equation gives \(\mathbb E[I_n g(I_n)]=\int n e^{-a_x}\mathbb E[g(I^x+1)]\,\mu(dx)\), and the first difference of the Poisson Stein solution is bounded by 1. This is the usual Palm version of the criterion, here with an explicit coupling.

Choose \(R_n=C_3(\log\log n)^{1/\eta}\) with \(C_3\) sufficiently large. On \(|x-y|\le R_n r_n\), the total number of fine dyadic cells that can contain \(y\) for any fixed \(x\) is \(O((1+R_n)^d)\), using side comparable to a small fixed multiple of \(r_n\). The integral of the first term of (8) on this region, including its outer Palm weight, is at most
\[
  C\,\mathbb E I_n (1+R_n)^d
       \sup_C \lambda_C e^{-h_0\lambda_C}=o(1),\qquad \lambda_C=n\mu(C),
\tag{9}
\]
by (7), with any fixed \(\epsilon<1\).

For the second term use the extra-mass comparison (5) from the finite-range proof on pairs at separation at most \(C_0 r_n\) for a fixed sufficiently large \(C_0\). That comparison only uses local positive and missing connection probabilities, so is valid without a finite support hypothesis for this bounded separation part. For larger separations, every \(z\) in \(C_y\) has \(1-h_x(z)\) bounded below by a positive constant, by (1) and the bounded fine-cell diameter, and \(h_y(z)\ge h_0\). Thus at every near pair with possible mutual nonedge, either \(a_y-B(x,y)\ge c\lambda_{C_y}\) or the analogous bound at \(x\) holds. The integrated second term is symmetric in \(x,y\), so splitting these two orientations, and bounding \(e^B-1\le e^B\), yields the same estimate as (9), with \(c\) in place of \(h_0\). This estimate includes shared-cell pairs.

For far pairs \(|x-y|>R_n r_n\), the first term is at most \(h(R_n)(\mathbb E I_n)^2=o(1)\). Every \(z\) has distance at least \(R_n r_n/2\) from one of the two sources, so
\[
           B(x,y)\le h(R_n/2)(a_x+a_y),\qquad B(x,y)\le a_x\wedge a_y .
\]
On pairs with \(a_x\vee a_y>D_0\log n\), the double coefficient after including the Palm weights is bounded by \(n^2 e^{-(a_x\vee a_y)}\le n^{2-D_0}\), negligible for fixed \(D_0>3\). On the remaining pairs \(B(x,y)\le 2D_0 h(R_n/2)\log n=o(1)\) by the choice of \(C_3\) and (1). Thus their contribution is \(o(1)(\mathbb E I_n)^2\). All terms of (8) integrated against the isolate intensity tend to zero; this proves the Poisson-input part of (2).

The fixed-count transfer of §4 in the finite-range manuscript uses only the one-point formula, independent edges and a same-radius coupling, not finite range. It applies verbatim with \(J_{r_n}(x)=a_x/n\): bounded means transfer between the two sample models, adding or deleting at most \(\sqrt n\log n\) points changes the number of isolates with probability \(o(1)\), and the two means differ by \(o(1)\). This completes (2).
