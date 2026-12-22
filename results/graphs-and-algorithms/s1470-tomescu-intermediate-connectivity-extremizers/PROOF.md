# Exact Tomescu extremizers in the upper part of the intermediate connectivity range

Research draft, 17 December 2026; targeted internal proof and literature audit completed 22 December 2026 (S1470). No external refereeing. This concerns only the number of proper \(k\)-colorings of a \(k\)-chromatic graph.

Let \(k\ge5\), \(r=k-1\), and \(\ell\) be fixed integers with
\[
     r(r-1)-\lfloor r/2\rfloor(r-2)\ \le\ \ell\ \le\ r(r-1).       \tag{1}
\]
Thus the lower endpoint is \(r^2/2\) for even \(r\), and \((r-1)(r+2)/2\) for odd \(r\). For these \(k\) the range lies wholly in \(k<\ell\). Put \(Q=r(r-1)-\ell\) and write \(Q=a(r-2)+b\), \(0\le b<r-2\).

**Theorem.** For every sufficiently large \(n\) (depending only on \(k,\ell\)), the following is, up to isomorphism, the unique \(\ell\)-connected \(k\)-chromatic \(n\)-vertex graph maximizing the number of proper \(k\)-colorings. Take parts \(X,Y,Z\) of sizes \(r,\ell,n-r-\ell\). Make \(X\) a clique, \(Y,Z\) independent, all \(YZ\) edges present, and all \(XZ\) edges absent. Specify the \(XY\) nonedges by listing for each \(y\in Y\) the subset \(T_y\subseteq X\) of its nonneighbors in \(X\):
* Choose \(a+\mathbf 1_{b>0}\) pairwise disjoint pairs in \(X\). Each of the first \(a\) pairs occurs as \(T_y\) for \(r-2\) vertices \(y\); the last pair, if present, occurs \(b\) times.
* For each \(x\in X\), add singleton columns \(T_y=\{x\}\) until \(x\) occurs in exactly \(r-1\) columns.

In particular this is a Type 2 extremizer in the terminology below, and never Type 1. The cases \(Q=0\) or \(b=0\) simply omit all pairs or the last pair, respectively.

## 1. Prior structure and the two feasibility conditions

The sole structural input is [Engbers, Erey, Fox and He, arXiv:1912.03236v1 (6 December 2019), Lemma 4.5 and Theorem 4.12(a)](https://arxiv.org/pdf/1912.03236v1), subsequently published in [SIAM J. Discrete Math. 35 (2021), 1478–1502](https://doi.org/10.1137/19M1306646), denoted EEFH. There is an admissible graph with at least \(k!(k-1)^{n-r-\ell}\) \(k\)-colorings: use the above parts and edges but all \(XY\) edges. Its spanning \(K_{\ell,n-\ell}\) ensures \(\ell\)-connectivity for \(n\ge2\ell\); it contains a \(k\)-clique and coloring \(Y\) with the color omitted on \(X\) gives the stated count. We apply Lemma 4.5 with the actual minimum degree \(d=\delta(G)\), rather than assuming it equals the required connectivity \(\ell\). Here \(d\ge\ell\). For a graph reaching the benchmark \(k!(k-1)^{n-r-\ell}\), the disjoint-cycle bound in Claim 1 of that lemma gives \(O_{k,\ell}(1)\) vertex-disjoint cycles: its upper bound is \(k(k-1)^{n-1}(1-(k-1)^{-2})^c\) with \(c\) disjoint cycles, using no minimum-degree assumption. By Erdős–Pósa there exists a feedback-vertex set of size \(O_{k,\ell}(1)\). For large \(n\) the remaining forest is nonempty and has a leaf or an isolate. Its degree in \(G\) is at most one plus the size of the feedback set, so \(d\) is bounded in terms of \(k,\ell\). Thus the finitely many size thresholds in Lemma 4.5 for \(\ell\le d\le O_{k,\ell}(1)\) can be taken simultaneously. Its benchmark at \(d\) is no bigger than the benchmark at \(\ell\), so the lemma applies. Types 3 and 4 are excluded by \(d\ge\ell>k-1\). Types 1 and 2 at \(d\) have \(k!(k-1)^{n-r-d}+O_{k,d}((k-2)^n)\) colorings: after fixing colors on their bounded head \(X\cup Y\), where \(|Y|=d\), the monochromatic \(Y\) branches give the first term, and all other branches leave at most \(k-2\) choices at each vertex of \(Z\). If \(d>\ell\), this falls short of the benchmark at \(\ell\) for large \(n\), uniformly over the finite range of \(d\). Consequently \(d=\ell\), and a maximizing graph is Type 1 or 2 with exactly the displayed part sizes.

With \(X=\{1,\ldots,r\}\), Type 1 means at least one column \(T_y=\varnothing\); Type 2 means that for every \(i\), a column \(T_y=\{i\}\) occurs. Both conditions may hold in other graphs. In the usual Type 1/2 description \(M_i=\{y:i\in T_y\}=Y\setminus N(i)\). The \(\ell\)-connectivity of the graph gives \(|M_i|\le r-1\).

Here are exact feasibility tests within the stated part pattern. Assume \(Z\) has at least \(\ell\) vertices. Then \(\ell\)-connectivity is equivalent to
\[
      \bigl|\{y:S\subseteq T_y\}\bigr|\le r-|S|
       \quad\text{for every nonempty }S\subseteq X .              \tag{2}
\]
In fact, deleting fewer than \(\ell\) vertices leaves nonempty \(Y\) and \(Z\) joined in a single component. The remaining \(X\), when nonempty, is a clique \(S\). The only possible disconnection is its separation from the \(YZ\) component, which requires removing \(X\setminus S\) and every vertex in \(N_Y(S)\). Conversely, this deletion disconnects whenever its size is below \(\ell\). Its size is \(r-|S|+\ell-|\{y:S\subseteq T_y\}|\), proving the equivalence, including \(S=X\).

For the chromatic number, \(X\) is an \(r\)-clique and the graph admits the \(k=r+1\) coloring with \(Y\) all in the unused color and \(Z\) in a color of \(X\). In any coloring with only \(r\) colors, fix the distinct row colors on \(X\); each \(y\) may choose only colors in \(T_y\), and at least one row color must be omitted on \(Y\) for \(Z\) to have an available color. An empty column forbids this immediately. If all columns are nonempty, omitting color \(i\) is possible if and only if there is no column \(T_y=\{i\}\): in that case choose independently any color from \(T_y\setminus\{i\}\) and color \(Z\) by \(i\). Thus, absent an empty column, the graph is \(k\)-chromatic if and only if every row has a singleton column. This also proves directly why the Type 1/2 options are exactly the chromatic ones within this part pattern.

For the candidate in the theorem the number of shared size-two columns is \(Q\). The total incidence count is \(r(r-1)\) and the number of columns is \(r(r-1)-Q=\ell\). The disjoint pairs exist by (1). The number of size-two columns through a row is at most \(r-2\), so the singleton completion gives at least one singleton in each row. The candidate is \(k\)-chromatic by the preceding test. To check (2), the singleton \(S\) case uses the row count \(r-1\); a pair \(S\) is in at most \(r-2\) columns; larger sets occur in no column. Thus the theorem's candidate is admissible.

## 2. Second and third coefficients as finite optimization

For any fixed Type 1/2 signature, fix the distinct colors \(1,\ldots,r\) on \(X\), and call the remaining color \(*\). For \(j=1,\ldots,k\), let \(A_j\) be the number of maps \(g:Y\to X\cup\{*\}\) with \(g(y)\in T_y\cup\{*\}\) using exactly \(j\) distinct colors. Each contributes \((k-j)^{n-r-\ell}\) extensions to \(Z\). Therefore the exact number of \(k\)-colorings is
\[
     P_G(k)=k!\sum_{j=1}^k A_j(k-j)^{n-r-\ell}.                    \tag{3}
\]
The factor is \((k)_r=k!\); there are finitely many signatures for fixed \(k,\ell\). Consequently for sufficiently large \(n\), it suffices to compare the coefficients in this expansion lexicographically up to the first strict inequality at a positive base. In particular a strict improvement in \(A_2\) or \(A_3\) dominates every subsequent term. This is an exact eventual extremizer statement, not just a third-order approximation.

Under Type 1, \(*\) must occur on \(Y\) in every coloring. Under Type 2, if \(*\) is absent then all \(r\) row colors occur there, by the singleton columns. Since \(r\ge4\), every coloring contributing to \(A_j\) for \(j\le3\) therefore uses \(*\). Hence \(A_1=1\) and
\[
          A_2=\sum_{i=1}^r(2^{|M_i|}-1).
\]
Indeed, for either type we can use row color \(i\) on any nonempty subset of \(M_i\), and at least one other \(y\) uses \(*\), because \(|M_i|\le r-1<\ell\). The candidate attains the termwise upper bound \(|M_i|=r-1\) for every \(i\). Therefore every extremizer has this same row size; otherwise \(A_2\) strictly loses.

For equal row sizes \(r-1\), put \(c_{ij}=|M_i\cap M_j|\). For palette \(\{*,i,j\}\), the number of colorings of \(Y\) allowed to use these colors is \(3^{c_{ij}}2^{2(r-1)-2c_{ij}}\). By inclusion-exclusion of missing \(i,j\) (and \(*\) cannot be absent in this palette),
\[
   A_3=2^{2(r-1)}\sum_{i<j}(3/4)^{c_{ij}}
                      -\binom r2(2^r-1).                         \tag{4}
\]
Thus the remaining objective is to maximize the strictly convex, strictly decreasing overlap reward summed over row pairs.

## 3. Overlap budget, extremizer and uniqueness

By (2) we have \(0\le c_{ij}\le r-2\). On the other hand,
\[
   \sum_{i<j}c_{ij}
       =\sum_{y\in Y}\binom{|T_y|}{2}
       \ge\sum_{y\in Y}(|T_y|-1)
       =r(r-1)-\ell=Q.                                         \tag{5}
\]
The inequality holds for every nonnegative integer column size, and equality holds exactly when every column has size 1 or 2 (zero gives a strict gap between \(0\) and \(-1\)). If the budget is larger than \(Q\), decreasing some positive entries to attain sum \(Q\) strictly improves the relaxed objective, since \(c\mapsto (3/4)^c\) is strictly decreasing. In the relaxed problem with sum \(Q\), cap \(r-2\), and integer entries, strict convexity transfers a unit from a positive smaller noncap entry to a larger noncap entry whenever there are two such entries, strictly improving the sum. Thus every maximizing multiset has exactly \(a\) entries at the cap, one entry \(b\) if \(b>0\), and all others zero. This is feasible as a graph in the theorem, so its \(A_3\) is best possible. Its exact value is
\[
  2^{2(r-1)}\left[\binom r2-a\bigl(1-(3/4)^{r-2}\bigr)
                          -\bigl(1-(3/4)^b\bigr)\right]
                      -\binom r2(2^r-1).                       \tag{6}
\]

If another signature attains this objective, (5) must be equality, so all columns are singleton or pair. Two cap pairs cannot share a row, as \(2(r-2)>r-1\) for \(r\ge4\). If the residual pair shares a row with a cap pair, it must have \(b=1\) by the row-size condition. This consumes all \(r-1\) incidences of that row in pair columns, leaving no singleton in that row. There are no empty columns, so the graph would be \(r\)-colorable by §1, contradiction. Hence all positive pairs are mutually disjoint. The singleton counts are forced by the row sizes, so the graph is isomorphic to the candidate; higher-order terms cannot change the optimum or create other extremizers. This proves the theorem.

For a small independent sanity check, at \(k=5\) expression (3) has rows \((A_1,\ldots,A_5)\) as follows, obtained by directly enumerating the at most \(3^\ell\) allowed maps on \(Y\):
* \(\ell=8\): \((1,28,238,604,425)\).
* \(\ell=9\): \((1,28,250,764,685)\).
* \(\ell=10\): \((1,28,266,984,1025)\).
* \(\ell=11\): \((1,28,278,1150,1615)\).
* \(\ell=12\): \((1,28,294,1373,2400)\).

## 4. Exact scope and priority

EEFH §5 (last two paragraphs) explicitly leaves the type and maximizing graph open in \(2k-4\le\ell\le(k-1)(k-2)\), aside from the dedicated \(k=4\) treatment in Corollary 4.13. Their Theorem 4.12(d) gives the exact (different, Type 1) graph when \(\ell\ge(k-1)(k-2)+1\). Our theorem gives an explicit unique Type 2 graph in range (1), lying wholly within the former exact-extremizer gap; it does not settle its lower part. Its proof uses the EEFH structural theorem and a sharp overlap-budget optimization. A focused search of citations to the 2019 paper, author publication lists, and the exact Type 1/2 intermediate-range phrasing did not find this range already settled. Related follow-ups on [independent sets](https://arxiv.org/abs/1907.03913) and [Widom–Rowlinson colorings](https://epublications.marquette.edu/math_fac/145/) concern different targets. The new general connected-graph theorem of [Sun, Wang and Zeng, arXiv:2612.11866v1](https://arxiv.org/abs/2612.11866v1) treats \(q\)-color counts without a connectivity threshold; neither its statement nor its proof is used here. In particular, this is not a new solution of the original Tomescu conjecture and does not claim arbitrary \(q>k\).
