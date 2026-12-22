# Complete lower Lévy classes for the longest shifted match

[Arratia–Waterman (1985)](https://doi.org/10.1016/0001-8708(85)90003-9) found the logarithmic strong law for the longest shifted contiguous matching block between two random words. [Grill, Entropy 27 (2025), 34, final Theorem 1 and §2](https://pmc.ncbi.nlm.nih.gov/articles/PMC11765012/) gives the upper Lévy classes for independent fair binary words but only partial lower classes. In particular his lower-lower bound loses a term \(2\log_2\log_2 n\) in the final paper (the 2024 preprint has a different lower-lower bound); §2 highlights the remaining lower-class gap. The following gives an exact convergence/divergence test for the full lower classes, for any fixed uniform alphabet. This concerns **contiguous** blocks, not the longest common subsequence allowing gaps.

Let \(s\ge2\) be an integer and \(X_i,Y_j\) two independent i.i.d. uniform sequences on \(s\) letters. Let \(M_n\) be the longest matching block fully present in the two length-\(n\) prefixes, and \(T_l=\min\{n:M_n\ge l\}\). Write \(\nu=1-1/s\). For any deterministic nondecreasing sequence of positive integers \(N_l\), put \(\lambda_l=\nu N_l^2s^{-l}\). Then
\[
 \boxed{\quad
 \mathbb P(T_l>N_l\ {\rm i.o.})=
 \begin{cases}
 0,&\sum_l e^{-\lambda_l}<\infty,\\
 1,&\sum_l e^{-\lambda_l}=\infty .
 \end{cases}\quad}                                                   \tag{1}
\]
Equivalently, for any integer nondecreasing unbounded \(a_n\), use \(N_l=\min\{n:a_n\ge l\}\) in (1). The event \(M_n<a_n\) infinitely often has exactly the probability in (1): in one direction evaluate at \(N_l\), and in the other use \(l=a_n\) and monotonicity of \(M_n\). For bounded \(a_n\) the event has probability zero, since matches of any fixed length eventually occur even without shifts, by independent disjoint block trials.

One explicit consequence, with \(\log_{3,s}n=\log_s(\log_s(\log_s n))\), is
\[
 \boxed{\quad
 \liminf_{n\to\infty}\bigl(M_n-2\log_s n+\log_{3,s}n\bigr)
   =\log_s\!\left(\frac{1-1/s}{\log s}\right)-1\quad \text{a.s.}
 \quad}                                                             \tag{2}
\]
The right-hand side for the fair binary case is \(\log_2(e)-2\), and \(\log s\) in the denominator is natural. The exact test (1) resolves finer boundaries as well as (2).

## 1. Declumped indicators and two-type Poisson approximation

For length \(l\) and prefix \(N\), take starts \(1\le i,j\le (N-l+1)_+\). The indicator \(I_l(i,j)\) requires \(X_i\cdots X_{i+l-1}=Y_j\cdots Y_{j+l-1}\), and also \(X_{i-1}\ne Y_{j-1}\) if \(i,j>1\). This is a match start which cannot be extended to its left. Either it is on a boundary, with probability \(s^{-l}\), or its probability is \(\nu s^{-l}\). A match can always be moved left along its diagonal until its leftmost start or the boundary; the first \(l\) letters of the longer match still fit. Thus \(M_N<l\) is exactly the event that the sum of these indicators is zero. Its total intensity is \(\nu N^2s^{-l}+O((lN+l^2)s^{-l})\), also when \(N<l\).

We will count one or two such families, possibly restricted in their starts, with no duplicate start \((i,j)\) across families. The standard dependency neighborhood consists of indicators sharing any underlying \(X\)-letter or \(Y\)-letter (including a predecessor if read). An indicator is independent of the entire collection outside this neighborhood because the underlying letter collections are disjoint.

For two starts on distinct alignment diagonals, their joint mean equals the product of their means **even when they share letters**. Draw each letter as a vertex of a bipartite graph, each required equality or inequality as an edge, and use one edge colour per indicator. Each colour is a matching of constant offset \(j-i\). A cycle would have to alternate the colours. Starting on the \(X\)-line, every two successive edges in such a cycle would change the \(X\)-index by the same nonzero difference of offsets, so no cycle can close. The graph is therefore a forest. Condition on a root letter in each component and expose the children. Every equality has conditional probability \(1/s\); every requested inequality has probability \(\nu\). This gives the product.

For distinct starts on the same diagonal, if the later start is no more than the earlier match length after the earlier start, its required predecessor inequality conflicts with an earlier required equality. The later start has both indices greater than one, so that inequality is present, even when the earlier start was on a boundary. Otherwise the two events use disjoint letters. Thus the joint mean of every pair of distinct indicators in the families is at most the product of its means. By [Arratia–Goldstein–Gordon (1989), Theorem 1](https://doi.org/10.1214/aop/1176991491), the error in using the Poisson zero probability for the total is bounded by an absolute constant times the sum over ordered neighboring pairs of the products of their means, including the diagonal pair once: their \(b_3=0\) and \(b_2\le b_1\).

For a single family this sum is \(O(lN^3s^{-2l})\): for each start, at most \(C(l+1)N\) other starts meet either of its two intervals of read letters. For families of lengths \(l<k\) in prefixes \(N_l,N_k\), a start of the first family has at most \(C(l+k+1)N_k\) neighbors of the second, so the cross-family sum is
\[
 O((l+k)N_l^2N_k\,s^{-l-k}).
                                                                         \tag{3}
\]
The same bounds hold when some starts are omitted. No approximation in either formula requires two indicators to be independent of their own neighbors as a group.

## 2. Joint absence at nested lengths

Set \(A_l=\{T_l>N_l\}\). For \(l<k\) let \(S_l\) be the allowed start square for length \(l\) at \(N_l\). The joint absence event is exactly absence in the whole \(l\)-family and in the \(k\)-family with starts in \(S_l\) **removed**. Indeed a \(k\)-indicator in \(S_l\) implies its corresponding \(l\)-indicator, including the identical boundary/predecessor convention. The two retained families now have no duplicate starts, as required in §1. The removed \(k\)-starts form a square of side \(\min((N_l-l+1)_+,(N_k-k+1)_+)\); this differs from \(N_l\) by at most \(k\) since \(N_k\ge N_l\).

For \(\lambda_l\le 2\log(l+2)\), the one-family estimate gives
\[
 \mathbb P(A_l)=e^{-\lambda_l}+O(l^3s^{-l/2}).                         \tag{4}
\]
For \(l<k\le2l\) with both \(\lambda_l\le2\log(l+2)\), \(\lambda_k\le2\log(k+2)\), the joint intensity is
\[
 \lambda_l+\lambda_k-s^{l-k}\lambda_l+O(l^3s^{-l/2}).
\]
Here the correction is the discarded early \(k\)-square, whose intensity is \(\nu N_l^2s^{-k}+O((kN_l+k^2)s^{-k})\). The uniform intensity errors are exponentially small since \(N_j\le C s^{j/2}\sqrt{\log(j+2)}\) under the respective truncations \(j=l,k\). By (3) and the two within-family bounds, the Poisson approximation error is \(O(l^3s^{-l/2})\) too. In (4) and here the powers of \(l\) are deliberately loose. It follows that
\[
 \mathbb P(A_l\cap A_k)=
 e^{-\lambda_l-\lambda_k+s^{l-k}\lambda_l}+O(l^3s^{-l/2}).
                                                                         \tag{5}
\]
The use of the small mixed intensity rather than a separate one-dimensional weak limit is what allows control of very rare events at nearby indices.

## 3. Exact Borel–Cantelli test

If the series in (1) converges, (4) handles the indices with \(\lambda_l\le2\log(l+2)\). On the remaining indices, decrease \(N_l\) to \(\lfloor s^{l/2}\sqrt{2\log(l+2)/\nu}\rfloor\). Its new parameter is \(2\log(l+2)+o(1)\), and \(A_l\) can only become more likely. The single-prefix bound gives a summable upper bound for these indices too. The first Borel–Cantelli lemma applies.

For divergence, restrict to \(\mathcal J=\{l:\lambda_l\le2\log(l+2)\}\), since the excluded terms of the series are summable. Write \(S_m=\sum_{l\in\mathcal J,\,l\le m}\mathbf1_{A_l}\); by (4), \(\mathbb E S_m\to\infty\). For near pairs \(l,k\in\mathcal J,\ l<k\le2l\), (4)–(5) give
\[
 \begin{split}
 \operatorname{Cov}(\mathbf1_{A_l},\mathbf1_{A_k})
 &\le e^{-\lambda_k}e^{-\lambda_l}\bigl(e^{s^{l-k}\lambda_l}-1\bigr)
      +O(l^3s^{-l/2})\\
 &\le C e^{-\lambda_k}s^{l-k}+O(l^3s^{-l/2}).
 \end{split}
\]
Indeed \(e^t-1\le te^t\) for \(t\ge0\), and
\(\lambda_l e^{-(1-s^{l-k})\lambda_l}\le C\) as \(s^{l-k}\le1/2\). The sum of the positive bounds is \(O(1+\mathbb E S_m)\), because there are at most \(l\) near partners per \(l\) and the other kernel is geometric in \(k-l\).

For far pairs \(k>2l\), let \(A_k'\) require no \(k\)-match whose two blocks are wholly in the two suffixes from \(N_l+1\) through \(N_k\). This event is independent of \(A_l\), and \(A_k\subseteq A_k'\). Any lost match has one of its two starts at most \(N_l\), so by a union bound
\[
 \operatorname{Cov}(\mathbf1_{A_l},\mathbf1_{A_k})
 \le \mathbb P(A_k'\setminus A_k)
 \le 2N_lN_k s^{-k}
 =2\nu^{-1}\sqrt{\lambda_l\lambda_k}\,s^{-(k-l)/2}.
\]
The positive bound is summable over all far pairs in \(\mathcal J\) by their logarithmic truncation and \(k-l>k/2\). Therefore \(\operatorname{Var}S_m\le C(1+\mathbb E S_m)\). Along a subsequence with mean at least \(j^2\), Chebyshev and Borel–Cantelli show \(S_m\to\infty\) a.s. along the subsequence. Hence \(A_l\) occurs infinitely often. This proves the full divergence direction without losing a sparsity factor in the series.

## 4. The sharp chronological and inverse thresholds

For \(a_n=\lfloor 2\log_s n-\log_{3,s}n+b\rfloor\) (eventually nondecreasing), inversion gives
\[
 \lambda_l=\frac{\nu s^{-b}}{\log s}(\log l-\log2+o(1)).
\]
Indeed first solve the continuous equation at level \(l\); it gives \(N_l^2s^{-l}=s^{-b}\log_s\log_s N_l\) up to exponentially small additive error after integer rounding. The continuous solution satisfies \(\log N_l=(l/2)\log s+O(\log\log l)\). Thus the exact lower-lower range is \(b< b_*=\log_s(\nu/\log s)\), and the lower-upper range is \(b\ge b_*\), including equality. Eventual \(M_n\ge\lfloor 2\log_s n-\log_{3,s}n+b\rfloor\) for rational \(b<b_*\) bounds the liminf residual below by \(b_*-1\). At \(b=b_*\), each strict violation is at least one integer below the floor, giving the reverse bound. This proves (2). The \(-1\) is not a floating-point approximation or an omitted lattice phase.

At inverse thresholds \(N_l=\lfloor s^{l/2}\sqrt{(\log l+\gamma\log\log l+\eta\log\log\log l)/\nu}\rfloor\) (monotone eventually), (1) gives infinitely many delays exactly when \(\gamma<1\), or \(\gamma=1\) and \(\eta\le1\). In particular
\[
 \limsup_l\frac{\nu s^{-l}T_l^2-\log l}{\log\log l}=1\quad\mathrm{a.s.}
\]
Here the logarithms written with no base are natural. Only monotonicity of the thresholds and the exact sum test are required; the last family is illustrative, not the scope of (1).

## 5. Relation to prior results

[Arratia–Gordon–Waterman, Annals of Statistics 14 (1986), 971–993, §§1, 4](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-071.pdf) already developed single-window declumping and the extreme-value distribution, with mean intensity \((1-p)mn p^l\) in their notation \(p=\mathbb P(X_1=Y_1)\). Distinct-diagonal equality comparisons for fair letters also underlie the older analysis. Neither the single-window law, the matched-block strong law, nor Grill's complementary upper classes are claimed new. The new ingredient is the mixed two-length absence calculation retaining exactly the unshadowed starts, together with the summable near/far covariance bounds; it yields the exact almost-sure series criterion at all monotone thresholds and the full lower-class answer beyond Grill (2025). Focused searches located no earlier complete lower-class test or exact limit (2) for the shifted two-word model. We do not assert this for nonuniform alphabets, insertions/deletions, or allowed mismatches.