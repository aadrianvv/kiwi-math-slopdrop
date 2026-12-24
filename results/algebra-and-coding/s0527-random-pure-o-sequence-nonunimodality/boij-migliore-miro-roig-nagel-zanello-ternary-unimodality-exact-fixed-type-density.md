# Ternary fixed-type nonunimodality: an exact limiting probability and counting rule

Research manuscript, 19 December 2026 UTC. Independently checked; no external peer review. This is the ternary companion to [the arbitrary-codimension positive-density construction](boij-migliore-miro-roig-nagel-zanello-positive-density-nonunimodal-pure-o-sequences.md).

**Theorem.** For every fixed \(t\ge1\), select a uniform \(t\)-element subset of the degree-\(d\) monomials in three variables. The probability of a nonunimodal pure Hilbert vector is
\[
                  P_t(d)=\pi_t+O_t(d^{-1}),                     \tag{1}
\]
where the rational number \(\pi_t\) is an effectively specified rational-polytope volume. The following are equivalent: \(\pi_t>0\); a nonunimodal ternary pure vector of type \(t\) exists in at least one socle degree; such vectors exist for all sufficiently large socle degrees. If these conditions hold, their distinct Hilbert vectors number \(\Theta_t(d^{2t})\). Both the count of subsets and the count of distinct nonunimodal vectors are effectively computable eventual quasipolynomials, with degree \(2t\) on every residue class when \(\pi_t>0\), and identically zero otherwise.

This gives a ternary fixed-type resolution of the asymptotic questions in [Boij–Migliore–Miró-Roig–Nagel–Zanello, Question 9.1(d),(e)](https://arxiv.org/pdf/1003.3825#page=74), as a volume/counting prescription, not a table or closed form for the constants or the smallest type. The preceding construction proves \(\pi_t>0\) for \(t\ge13\); earlier ternary unimodality at type up through three implies \(\pi_t=0\) there. No claim is made about the unknown intermediate types.

## 1. Exact sampling of a linear spline

Let \(A_i=(A_{i1},A_{i2},A_{i3})\) be the exponent rows, \(E=d+3\), and put \(\beta_{ij}=(A_{ij}+1)/E\). Thus each \(\beta_i\) is in the unit simplex. For nonempty \(S\subseteq[t]\) and \(J\subseteq[3]\) put
\[
 w_{S,J}=(-1)^{|S|+1+|J|},\qquad
 L_{S,J}(\boldsymbol\beta)=\sum_{j\in J}\min_{i\in S}\beta_{ij}.
\]
The continuous slice area of the union of boxes \(\bigcup_i[0,\beta_i]\), in the two free coordinates, is
\[
 V_{\boldsymbol\beta}(s)=\tfrac12\sum_{S,J} w_{S,J}
                                    (s-L_{S,J}(\boldsymbol\beta))_+^2 .
\]
This follows by inclusion-exclusion from the area \(s_+^2/2\) of an unrestricted nonnegative sum slice: translating any chosen set of coordinate constraints gives exactly the shifted area. Write
\[
          G(\boldsymbol\beta,s)=V'_{\boldsymbol\beta}(s)
              =\sum_{S,J} w_{S,J}(s-L_{S,J}(\boldsymbol\beta))_+ .
\]
For \(h\) the discrete Hilbert vector and \(h_{-1}=0\), the sparse numerator formula and the coefficient of \((1-z)^{-2}\) give the identity
\[
                 h_j-h_{j-1}=E\,G(\boldsymbol\beta,(j+1)/E).
                                                                    \tag{2}
\]
Indeed \(EL_{S,J}\) is the corresponding sum of shifted integer caps and the coefficient from its term is \((j+1-EL_{S,J})_+\) exactly. No asymptotic approximation occurs in (2).

Let \(\mathcal E_t\) be the set of labeled continuous cap tuples for which there are \(0<s_-<s_+<1\) with \(G(\boldsymbol\beta,s_-)<0<G(\boldsymbol\beta,s_+)\). This is open by continuity and strict inequalities. It is also semilinear over the rationals: on finitely many regions on which the coordinate minima and active positive parts are fixed, \(G\) is rational linear in \((\boldsymbol\beta,s)\). Expand the two tests into a finite disjunction and eliminate the two witness coordinates by rational linear inequalities, allowing strict inequalities. Thus
\[
                    \pi_t=2^t\operatorname{vol}_{2t}(\mathcal E_t)
\]
is an effective rational number, since each simplex has area \(1/2\) in its free coordinates and rational polytopes have rational volume.

## 2. Approximation error and positivity equivalence

Every discrete failure gives membership of its shifted cap tuple in \(\mathcal E_t\) by (2). Conversely, the continuous sign intervals can be subdivided using a fixed finite list of candidate affine endpoints in the cap parameters. Include \(0,1\), the \(L_{S,J}\) in each linear branch, and the zero of each nonconstant linear branch of \(G\) as a function of \(s\); the latter is rational affine in the caps because the \(s\)-slope is a fixed integer in that branch. Branches constant in \(s\) need no root. Ignore pairs of endpoint formulas which are identically equal. Apart from the \(O(1/E)\)-thick slabs where two different endpoint formulas differ by at most \(8/E\), any nonempty sign interval between consecutive endpoints in \((0,1)\) contains an interior sample \((j+1)/E\) with \(1\le j\le d\). This follows from its length greater than \(8/E\); trimming the grid gaps at the two overall endpoints loses at most \(4/E\). Consequently any continuous negative-then-positive pair is detected by the grid outside those slabs. A formula difference that is a nonzero constant gives no exceptional slab for large \(E\); otherwise the exceptional lattice count is \(O_t(E^{2t-1})\).

The shifted lattice points have coordinates at least \(1/E\); these boundary slices and the boundary of the finite polyhedral description of \(\mathcal E_t\) also cause only \(O_t(E^{2t-1})\) error by the grid-cube count. Repeated rows cause only \(O_t(E^{2t-2})\) error. Uniform unordered sampling is equivalent to uniform ordered sampling with distinct rows, since each subset has exactly \(t!\) labelings. These estimates prove (1).

If a discrete failure ever occurs, its continuous tuple belongs to the relatively open set \(\mathcal E_t\). A nonempty relatively open subset of the product simplex has positive coordinate volume, even if the given tuple meets a face. Conversely positive volume and (1) imply discrete failures for every sufficiently large \(d\). For the count of distinct Hilbert vectors, use the generic bounded-fiber result of [the all-codimension companion, §3](boij-migliore-miro-roig-nagel-zanello-positive-density-nonunimodal-pure-o-sequences.md) in a nonempty open subregion of \(\mathcal E_t\), or directly outside the \(O_t(E^{2t-1})\) exceptional lattice points. This proves \(\Theta_t(d^{2t})\) when the limit is positive. In particular, if the limiting constant is zero, no finite exception is possible.

## 3. Exact eventual counts

For fixed \(t\), the conditions that the integer cap rows are distinct, have sum \(d\), and are in lexicographic order are Presburger conditions. By (2), nonunimodality is the existence of two integer ranks \(1\le j<k\le d\) satisfying a negative and a positive linear-spline test, respectively. Written using \(E G\), all the minimum and positive-part operations are on linear integer expressions, so this is again Presburger. Thus [Woods’s theorem](https://arxiv.org/pdf/1211.0020#page=3) gives eventual quasipolynomiality for the number of subsets and an effective prescription. To count distinct vectors, choose instead the lexicographically least tuple in each Hilbert-vector fiber, using equality of the finite numerator expressions as in [the earlier pure census, §1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/algebra/boij-migliore-miro-roig-nagel-zanello-pure-o-sequence-fixed-rank-census.md). This is another Presburger condition and does not change the failure test within a fiber. The asymptotic counts in §§1–2 and the uniform distinct-vector lower bound imply degree exactly \(2t\) on each eventual residue class when \(\pi_t>0\). For the subset count, the leading term is explicitly \(\pi_t d^{2t}/(2^t t!)\).
