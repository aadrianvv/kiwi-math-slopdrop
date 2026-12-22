# The volume entropy and local limit of the metric polytope

Let \(\operatorname{Met}_n\) be the closed polytope of edge labels \(x_{ij}\in[0,1]\) on \(K_n\) with, on each triangle,
\[
 x_1\le x_2+x_3,\quad x_2\le x_1+x_3,\quad
 x_3\le x_1+x_2,\quad x_1+x_2+x_3\le2 .
\]
Write \(m=\binom n2\) and \(V_n\) for ordinary \(m\)-dimensional Lebesgue volume. This is the perimeter-bounded metric polytope in [Avis–Devroye–Deza, Definition 2.3](https://arxiv.org/pdf/2604.16735#page=4), not the polytope of diameter-bounded distances with just the three triangle inequalities. We prove:
\[
 -\lim_{n\to\infty}\frac{\log V_n}{m}=\log 3 .
\]
This determines their [2026 Open Problem 1, conclusion](https://arxiv.org/pdf/2604.16735#page=18), where the interval \([0.7027,\log3]\) was known. The older question of bounds for \(V_n\) appears, for example, in [the 2011 MathOverflow discussion](https://mathoverflow.net/questions/52661/estimating-the-volume-of-the-metric-polytope); we do not date the exact 2026 formulation to that discussion.

In addition, for every fixed \(\delta,\epsilon>0\), the fraction of edges of a uniform \(\operatorname{Met}_n\) point outside \([1/3-\delta,2/3+\delta]\) is at least \(\epsilon\) with probability at most \(\exp(-c_{\delta,\epsilon}n^2)\) for some \(c_{\delta,\epsilon}>0\) and all large \(n\). Each fixed finite collection of edge coordinates converges in total variation to independent \(\operatorname{Unif}[1/3,2/3]\). Finally,
\[
 \log V_n \ \ge\ -m\log3+\left(\frac29+o(1)\right)n^{3/2}.
\]
No matching upper bound at the \(n^{3/2}\) scale is claimed.

## 1. The unique local maximum-volume box

For a triangle call \(\prod_{i=1}^3 [l_i,u_i]\) an admissible box if all its points obey the four inequalities. Then \(u_i\le l_j+l_k\) for each permutation \((i,j,k)\), and \(\sum_i u_i\le2\). Writing \(U=\sum u_i\) and \(L=\sum l_i\), we get \(U\le2L\), so \(\sum(u_i-l_i)\le U/2\le1\). By AM–GM, its volume is at most \(1/27\). Equality forces \(U=2\), \(L=1\), all widths equal to \(1/3\), and \(u_i=l_j+l_k\) for each \(i\); hence every \(l_i=1/3,\ u_i=2/3\). The reasoning also applies to a product of measurable side sets with zero volume of violations, by taking essential interval hulls. Indeed every linear corner violation would occupy positive product measure near the associated essential endpoints. Products with a zero-measure side are irrelevant to volume maximization.

The box \([1/3,2/3]^m\subset\operatorname{Met}_n\) gives the lower bound, and multiplying the triangle bound counts each edge exactly \(n-2\) times, so the maximum volume of an admissible \(m\)-box is exactly \(3^{-m}\). The first claimed asymptotic already follows from [Falgas-Ravry–Hancock–Strömberg–Uzzell, Theorem 1.16](https://onlinelibrary.wiley.com/doi/full/10.1002/jgt.22951) for the complete-graph edge embeddings and the hereditary property \(\operatorname{Met}_n\). Their §3.2 uses the same general method for the **different** three-inequality metric polytope, whose entropy constant is \(\log2\).

## 2. Tilted containers give the exponentially typical central coordinates

Here is a stability argument using the exact continuity/measure clause of the same authors' Theorem 1.12. Fix \(0<\delta<1/3\), let \(J=[1/3-\delta,2/3+\delta]\), and put \(f_t(x)=\exp(t\,1_{[0,1]\setminus J}(x))\). The admissible triangle endpoint vectors form a compact set. Among those with some endpoint at or beyond either endpoint of \(J\) on its outside, the unique maximizer above is excluded; their volumes are bounded by some \(v_\delta<1/27\) (take zero if this class is empty). Choose \(t>0\) so \(e^{3t}v_\delta<1/27\). Every exactly admissible triangle box then has tilted volume \(\int\prod_i f_t(x_i)\,dx\le1/27\): if it stays in \(J^3\) there is no tilt, and otherwise the strict gap absorbs the tilt.

We need a version for measurable side sets \(A_1,A_2,A_3\subset[0,1]\) where the volume of violations is **absolute** and less than \(\eta^3\), with \(\eta>0\) small. If one side has measure at most \(2\eta\), the tilted product is at most \(2\eta e^{3t}\). Otherwise trim measure \(\eta\) from each end of each side; the remaining side is contained in an interval \([l_i,u_i]\), whose excluded lower and upper tails each have measure \(\eta\) and run below \(l_i\), above \(u_i\), respectively. The quantile endpoints exist by continuity of Lebesgue measure cut off at a threshold. If these intervals made any forbidden corner, the corresponding three upper/lower tails would produce a set of violations of volume at least \(\eta^3\). Thus the trimmed intervals make an admissible triangle box. Its tilted product is at most \(1/27\), and recovering the trimmed tails increases each side integral by at most \(2\eta e^t\). Consequently any such triangle product has tilted volume at most \(1/27+C_t\eta\).

Theorem 1.12 applies because coordinate projection induced by a vertex subset preserves every inequality, and complete graphs with induced edge embeddings form its good set-sequence with embeddings. For any fixed \(\alpha>0\), it covers \(\operatorname{Met}_n\) up to a Lebesgue-null set by at most \(e^{\alpha m}\) measurable product boxes, in each of which the average absolute triangle-projection violation volume is \(<\alpha\). The theorem implements finite-palette approximation of these measurable data; no boxes of zero volume and no null set affect any integral here. Embeddings are ordered injections of three vertices, but symmetry makes their averages the same as over unordered triangles.

In each container, at most an \(\alpha/\eta^3\) fraction of triangle boxes have violation volume \(\ge\eta^3\). A bad triangle's tilted product is at most \(e^{3t}\). Multiplying all local bounds and taking the \((n-2)\)-nd root bounds the tilted volume of the full container. Define \(Z_n(t)=\int_{\operatorname{Met}_n}\prod_{e}f_t(x_e)\,dx\). For \(\eta\) small and \(\alpha<\eta^3\) we obtain
\[
 \limsup_n m^{-1}\log Z_n(t)\le
 \alpha+\frac13\left[\left(1-\frac{\alpha}{\eta^3}\right)\log\left(\frac1{27}+C_t\eta\right)
            +\frac{\alpha}{\eta^3}\,3t\right].
\]
Let first \(\alpha\downarrow0\) for fixed \(\eta\), then \(\eta\downarrow0\). The central cube gives the matching lower bound both for \(Z_n(t)\) and for \(V_n\). Thus \(\log Z_n(t)= -m\log3+o(m)\) and \(Z_n(t)/V_n=\exp(o(m))\). The exponential Markov bound is \(e^{-t\epsilon m+o(m)}\), proving the asserted exceptional-edge estimate.

## 3. Fixed labelled marginals in total variation

By vertex exchangeability and the previous estimate, a given edge lies outside \(J_\delta\) with probability \(o(1)\) for each fixed \(\delta>0\): bound its probability, equal to the expected fraction, by \(\epsilon+\Pr(\text{fraction}\ge\epsilon)\), and then send \(\epsilon\downarrow0\). For \(0<\delta<1/3\) let \(\nu_\delta\) be the mixture of mass \(1-\delta\) uniform on \(J_\delta\) and mass \(\delta\) uniform on its complement in \([0,1]\). Its density \(p_\delta\) is bounded and bounded away from zero at each fixed \(\delta\). For the full uniform law \(\mu_n\),
\[
 \frac1m D(\mu_n\Vert\nu_\delta^{\otimes m})
 =-\frac{\log V_n}{m}-\mathbb E_{\mu_n}\log p_\delta(x_{12})
 \longrightarrow \log\frac{1+6\delta}{1-\delta}.
\]
For a fixed \(k\) use entropy Shearer on the sets of edges spanned by the \(k\)-vertex subsets of \([n]\). Each edge appears \(\binom{n-2}{k-2}\) times, and the product reference log-density is additive, so relative entropy of the marginal on \([k]\) against \(\nu_\delta^{\otimes\binom k2}\) is at most \(\binom k2/m\) times the full relative entropy. This is ordinary differential entropy Shearer (or the KL version), applicable here since all densities have finite differential entropy for each fixed \(n\): the full law has a bounded density on a bounded cube, and so do its marginals. Pinsker and then \(\delta\downarrow0\) give the claim. Every fixed collection of coordinates sits in one such \([k]\).

## 4. A subleading lower bound

In the expanded cube with side interval \([1/3-a,2/3+a]\), let each edge be sampled independently and uniformly, where \(a=c/\sqrt n>0\) and \(c\) is fixed. Put \(L=1/3+2a\). On a triangle each of its four inequality violations is a corner simplex of volume \((3a)^3/6\), because the slack of its violating corner is \(3a<L\) for large \(n\). The three individual triangle failures are disjoint by nonnegativity, and a triangle failure and a perimeter failure would imply some edge exceeds \(1\), impossible here. Thus the bad-triangle probability is
\[
 p=\frac{18a^3}{L^3}=(486c^3+o(1))n^{-3/2}.
\]
The dependency graph of bad events has maximum degree \(d\le3(n-3)\), by sharing an edge. As \(dp=o(1)\), in the symmetric local lemma use \(z=p(1+4dp)\), for which \(p\le z(1-z)^d\) for all large \(n\), by \((1-z)^d\ge1-dz\). The quantitative local lemma gives avoidance probability at least \((1-z)^{\binom n3}\). Thus
\[
 \begin{split}
 \log V_n &\ge m\log L +\binom n3\log(1-z)\\
           &=-m\log3+(3c-81c^3+o(1))n^{3/2}.
 \end{split}
\]
Choose \(c=1/9\) for \(2/9\). This is a perimeter-bounded analogue of [Kozma–Meyerovitch–Peled–Samotij, Theorem 1.2 and §2.1](https://arxiv.org/abs/2104.01689), whose ordinary metric-polytope estimate concerns a different feasible set.
