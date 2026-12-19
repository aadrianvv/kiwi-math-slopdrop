# Ordered cut-limit classification at the fractional local-dimension maximum

Let \(P_n\) have \(n\) points and let \(L_n\) be any full linear extension. Write \(C(P_n,L_n)\) for its symmetric comparability adjacency matrix as a \([0,1]^2\) step kernel in that order. Write \(W_\alpha\), \(0\le\alpha\le1/2\), for the symmetric kernel with consecutive intervals \(A_-,B,A_+\) of lengths \(\alpha,1/2,1/2-\alpha\), respectively. It is zero within each interval, one across \(A_-\times A_+\), and \(1-1/e\) across either outer interval and \(B\), with symmetric counterparts. Use the cut norm \(\|W\|_\square=\sup_{S,T}|\int_{S\times T}W|\), with no relabeling.

If \(\operatorname{fldim}(P_n)=(1/(4e)+o(1))n/\log n\), then for every choice of \(L_n\),
\[
                 \inf_{0\le\alpha\le1/2}
                      \|C(P_n,L_n)-W_\alpha\|_\square\longrightarrow0.          \tag{1}
\]
Conversely, every \(W_\alpha\) is the aligned limit of an asymptotically extremal sequence. Thus these, including the two-level endpoints, are exactly the possible ordered cut limits of near-maximal posets. This does **not** say cut convergence to one of these kernels forces large local dimension: an explicit blow-up argument below shows it does not.

This uses the upper bound mechanism in the same-project [sharp Smith–Trotter theorem](smith-trotter-fractional-local-dimension-sharp-all-posets.md), whose directional construction is from the [fractional multipartite partition companion](csirmaz-ligeti-tardos-optimal-fractional-local-multipartite-partitions.md). The random reversal-count lower bound is an extension to three levels of the weighted version of the pointwise density argument in [Kim et al., *On difference graphs and the local dimension of posets*, Proposition 13](https://arxiv.org/pdf/1803.08641#page=4). The new content here is the necessity of the ordered template, and the complete list of attainable limiting templates, not a second answer to Smith–Trotter's growth question.

## 1. Saturating the weighted orientation

Use the ordered regularity decomposition and removal of high-irregularity blocks and high-deviation vertices in §§2–3 of the sharp theorem. Denote the number and size of the original principal blocks by \(K,s\); call the retained medium-pair graph \(G\), keeping discarded blocks as isolated vertices of \(G\). For \(ij\in E(G)\) write \(q_{ij}=1-p_{ij}\), where \(p_{ij}\) is comparability density, and assign that edge demand
\[
                          w_{ij}=f(q_{ij}),\qquad f(q)=q\log(1/q).
\]
The graph \(G\) is triangle-free. The smallest possible maximum received demand in a fractional orientation is exactly
\[
                t_G=\max_{\varnothing\ne J\subseteq[K]}
                            \frac{\sum_{ij\in E(G[J])}w_{ij}}{|J|},              \tag{2}
\]
by the same flow argument, with \(w_{ij}\) in place of unit edge supplies; necessity is immediate by summing loads in \(J\). Pass to an oriented distribution of demands and use the incoming fractions (divide by \(w_{ij}>0\)) to mix the two directional rectangle partitions on each medium pair.

At a nondeviating target vertex the local degree density differs from \(q_{ij}\) by at most \(\epsilon\), so the target-load bound from (2) of the sharp theorem is \(s/\log s\) times \(w_{ij}+\omega_f(\epsilon)+o_\epsilon(1)\), where \(\omega_f\) is the uniform continuity modulus of \(f\) on \([0,1]\). A retained vertex has at most \(\sqrt\epsilon K\) deviating partners, which can still be charged the worst bound \(1/e+o_\epsilon(1)\). A finite sum of negligible source loads and all the remaining classes of pairs are handled exactly as in the sharp theorem. Thus the bound in that theorem strengthens to
\[
 \operatorname{fldim}(P_n)\le
           \frac{s}{\log s}\,t_G+
             \bigl(\omega_f(\epsilon)+o_{\epsilon\downarrow0}(1)+o_{n\to\infty;\epsilon}(1)\bigr)
                         \frac n{\log n}.                                    \tag{3}
\]
These errors are uniform in the poset and in \(L_n\). Choose \(\epsilon=\epsilon_n\downarrow0\) slowly, using the fixed-\(\epsilon\) bounds successively when \(n\) is large enough; ensure \(K\to\infty\), \(\epsilon s\to\infty\) and \(\log s/\log n\to1\), which is possible by \(m\le K\le K_\epsilon\) and \(Ks\ge(1-\epsilon)n\). Near extremality forces \(t_G\ge(1/(4e)-o(1))K\). For a maximizing \(J\) in (2), Mantel and \(f\le1/e\) give \(t_G\le|J|/(4e)\), hence \(|J|=(1-o(1))K\). Consequently
\[
      e(G)\ge(1/4-o(1))K^2,\qquad
      \sum_{ij\in E(G)}(1/e-w_{ij})=o(K^2).                                   \tag{4}
\]

Here is the elementary Mantel stability needed. In a triangle-free graph with \(K\) vertices take the neighborhood \(R\) of a maximum-degree vertex, of size \(d\), and its complement \(T\). The set \(R\) is independent, and summing degrees on \(T\) gives \(e(G)+e(T)\le d(K-d)\). Under (4) it follows that \(d=K/2+o(K)\), \(e(T)=o(K^2)\), and only \(o(K^2)\) pairs across \(R,T\) are not edges of \(G\). Color the blocks red and blue according to \(R,T\). Since \(f''(q)=-1/q\le-1\) and \(f\) is maximized at \(q=1/e\), the second inequality of (4) implies \(\sum_{ij\in E(G)}(q_{ij}-1/e)^2=o(K^2)\). In particular all except \(o(K^2)\) opposite-colored pairs are regular medium pairs with \(|q_{ij}-1/e|=o(1)\) uniformly over the remaining pairs. Call those pairs good; both color classes have \(K/2+o(K)\) blocks.

## 2. Transitivity forces at most three macroscopic runs

Order the blocks by original \(L_n\)-interval, with any order within an interval. There is no alternating four-block sequence from four distinct original intervals all of whose opposite-color pairs are good. Indeed, label its blocks in order \(D_1,D_2,D_3,D_4\); consecutively adjacent and first–last pairs are opposite-colored. By the regular-pair propagation used in the sharp theorem, all but \(\epsilon s+1\) vertices \(x\) of \(D_1\) are below all but \(\epsilon s+1\) vertices of \(D_3\), using the two good pairs via \(D_2\). For each such \(x\), its upper-neighbor set in \(D_3\) occupies more than an \(\epsilon\) fraction there, so regularity and positive density of \(D_3D_4\) imply that all but \(\epsilon s+1\) vertices of \(D_4\) lie above some member of that set. Thus the \(D_1D_4\) density is at least \(1-2\epsilon-O(1/s)>1-\delta\) for the slowly chosen decomposition, contradicting that pair being good. This does not require the same-color pair \(D_1D_3\) to be regular.

There are only \(o(K^4)\) alternating quadruples in the ordered color word. A quadruple with distinct original intervals needs a nongood opposite pair, costing at most \(o(K^2)K^2\) choices. Quadruples with repeated original intervals likewise number \(o(K^4)\): each original interval contains at most \((\epsilon n+1)/s=O(\epsilon K)+o(K)\) blocks.

For clarity, a binary word of length \(K\) with \(o(K^4)\) alternating four-subsequences can be brought to at most three runs by deleting \(o(K)\) positions. Choose \(\beta\downarrow0\) so slowly that the number is \(o(\beta^8 K^4)\) and \(\beta^2K\to\infty\). Divide the word into chunks of length \(\lfloor\beta K\rfloor\) and a final remainder. A chunk supports a color if it contains at least \(\beta^2K\) occurrences of that color. Four distinct ordered chunks supporting alternating colors would supply at least \(\beta^8K^4\) quadruples. Therefore at most three chunks support both colors. Delete those chunks and the final remainder, then delete the fewer than \(\beta^2K\) minority positions in each other chunk. Each remaining chunk is nonempty and monochromatic. Its word has at most three runs, else picking one position from four successive runs gives the forbidden supported pattern. This proves the deletion assertion.

Both colors still occupy \(K/2+o(K)\) blocks. For three runs name the center color blue and the outer color red. For two runs take one red and one blue, allowing an empty outer red run on the other side. The two cuts separating the runs can be moved to original \(L_n\)-interval boundaries, at a cost of removing only \(o(K)\) more blocks (at most two entire original intervals); this avoids any problem with interleaved vertices inside an interval. The corresponding actual consecutive vertex intervals \(A_-,B,A_+\) have \(|B|=n/2+o(n)\), after allowing the original exceptional set \(V_0\) and the \(o(K)\) removed blocks as errors of \(o(n)\) vertices.

## 3. Comparability limits inside and between runs

Remove, for estimation only, another \(o(K)\) blocks so that every remaining block has \(o(K)\) nongood opposite-color partners; this is possible by the \(o(K^2)\) bound and Markov's inequality. Any remaining red pair across the two outer runs has a common good blue partner in the middle, since the middle still has \(K/2+o(K)\) blocks. Propagation gives comparability density at least \(1-2\epsilon-O(1/s)\) between the red pair.

Within a run, consider a regular pair of remaining blocks from distinct original intervals. It has a common good opposite-colored partner on one side of the run: for a red run use the blue middle, and for the blue middle use a red outer run containing at least \(K/4-o(K)\) blocks. If the same-run pair had comparability density at least \(\delta\), applying the same propagation to this pair and the adjacent good opposite pair in their order would make the other good opposite pair nearly fully comparable, a contradiction. So these same-run pairs have comparability density below \(\delta\). Irregular pairs, pairs in the same original interval, the dropped vertices, and equal-block boxes together occupy \(o(n^2)\) matrix entries. Across each adjacent pair of runs, all but \(o(K^2)\) block pairs are good and have density \(1-1/e+o(1)\).

This implies aligned cut convergence to the stated profile. Within runs and between the two outer runs, the discrepancy is even \(o(n^2)\) in entrywise absolute sum. For each regular good between-color box, every rectangle cut from its two blocks has discrepancy relative to the constant density of the box at most \(\epsilon s^2\): regularity if both subsets have sizes at least \(\epsilon s\), and the trivial area bound otherwise. Also replace its constant density by \(1-1/e\), costing \(o(s^2)\) uniformly on good boxes. Summing over boxes and dividing by \(n^2\) bounds the cut norm by \(o(1)\). Moving the middle interval’s length from \(1/2+o(1)\) to exactly \(1/2\), clipping the first boundary to \([0,1/2]\) if necessary, changes only \(o(1)\) kernel area. This proves (1).

## 4. Every template occurs, but its cut limit is not sufficient

Fix \(\alpha\in[0,1/2]\). Use consecutive antichain levels \(A_-,B,A_+\) with rounded proportions \(\alpha,1/2,1/2-\alpha\), make every \(A_-\)-point below every \(A_+\)-point, and independently make each pair in \(A_-\times B\) and \(B\times A_+\) incomparable with probability \(q=1/e\), otherwise comparable upward. These prescriptions are transitive, because the only two-step chain spans the two outer levels, already fully ordered. Bernoulli concentration and a union bound over all rectangle subpairs show aligned cut convergence to \(W_\alpha\): for any fixed \(\eta>0\) the probability that a rectangle sum deviates by \(\eta n^2\) is at most \(\exp(-c_\eta n^2+O(n))\), even after all choices. About \(qn^2/4\) independent middle-to-outer pairs are incomparable, and each requires one reversal opposite to the chosen level ordering. A list with \(j\) such backwards pairs is valid only if all \(j\) are incomparable, with probability \(q^j\). The ordered-list union bound in the sharp theorem is unchanged, so the load is at least \((1-o(1))n/(4e\log n)\) with high probability. The sharp upper bound gives equality to first order. This also supplies deterministic asymptotically extremal realizations for each \(\alpha\).

Conversely, replacing each point of any such \(m\)-point realization by an antichain of \(m^2\) twins keeps its aligned comparability step kernel unchanged. Every PLE of the small poset lifts by replacing each selected point with a consecutive twin block in a fixed order; two full extensions with opposite twin orders cover both directions within each block. Hence the blow-up has fractional local dimension at most \(\operatorname{fldim}(P_m)+2\) on \(m^3\) points, in particular \(o(m^3/\log(m^3))\). It has the same ordered cut limit \(W_\alpha\). Thus the theorem classifies limits **of** near-extremizers and does not promote cut convergence to a numerical extremality criterion.
