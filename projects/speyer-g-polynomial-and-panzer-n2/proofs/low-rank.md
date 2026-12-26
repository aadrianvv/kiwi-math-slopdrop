# Coefficientwise positivity through rank or corank five

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/p2c.md)

**Lean 4 (✅ full ranked closure):** [`speyer_small_nominal_degree_nonnegative`](../../../formalization/KiwiLean/SpeyerP2cFull.lean)
checks both clauses below, using the verified nominal penultimate theorem, a direct circuit-elimination proof of the rank-six bound, and local rank-five/rank-six structural circuit arguments. The [strict 613-module cold replay](../../../formalization/P2C-SCOPE.md) passed with 880 reports using only `propext`, `Classical.choice`, and `Quot.sound`; no literature circumference theorem or external certificate remains as a Lean premise.

## Statement

Let $`M`$ be a matroid on $`n`$ elements of rank $`r`$ and corank $`c=n-r`$, let $`g_M(t)`$ be Speyer's $`g`$-polynomial (normalised as in Fink–Shaw–Speyer §1; facts (G1)–(G6) of the [quadratic proof](quadratic.md#setup-and-notation)), $`g_i(M)=[t^i]g_M(t)`$, and $`d=\min(r,c)`$.

**Theorem.** (a) If $`d\le5`$, every coefficient of $`g_M(t)`$ is nonnegative. (b) If $`d\le6`$, then $`g_3(M)\ge0`$.

Nothing is claimed for $`g_4`$ when $`d=6`$ (the rank-six quartic is a separate proposed item) or for any matroid with $`d\ge7`$. The inputs are: $`g_1=\beta\ge0`$ (Speyer); the nominal top coefficient $`g_d\ge0`$ (Berget–Fink, Theorem E); the [quadratic theorem](quadratic.md) and its identity (1); the [nominal penultimate theorem](penultimate.md); and two circumference theorems for 3-connected matroids cited below.

## Reductions

Write $`d=\min(r,c)`$. Duality ($`g_{M^*}=g_M`$) allows rank $`r=d`$. The degree bound is $`d`$, the linear term is the beta invariant, and the nominal top term is nonnegative by the established $`\omega`$ theorem. Since every nonempty component has zero constant term, multiplication proves any low-degree claims about direct sums from the corresponding claims for their factors. A loop or coloop makes the polynomial zero.

## All coefficients if $`d\le5`$; the cubic if $`d\le6`$

For $`d\le4`$, the linear, top, [quadratic](quadratic.md), and [penultimate](penultimate.md) coefficients exhaust the polynomial. For rank five, it remains only the cubic. We recall the full cubic argument, which also treats rank six.

If $`M=A\oplus_2 B`$, its rank is $`r(A)+r(B)-1`$, and its polynomial is $`g_Ag_B/t`$. Any proper 2-separation of a connected matroid decomposes with both factors having fewer elements than $`M`$, and both ranks are at most $`r(M)`$. In the cubic above, each factor contributes either a cubic against a linear term or a quadratic against a quadratic. Induction therefore reduces the cubic for rank five or six to a 3-connected matroid on at least four points. Its single-element deletions and contractions are connected.

(A connected matroid on at most three elements has rank or corank at most one, so its cubic is zero. If $`M`$ is 3-connected with $`|E|\ge4`$, a 1-separation of $`M\setminus e`$ or $`M/e`$ would give a 2-separation of $`M`$ or a series or parallel pair, which is impossible.)

Put $`D=M\setminus e`$, $`K=M/e`$. The mixed formula (1) of the [quadratic proof](quadratic.md) with $`i=3`$ (valid since $`M`$, $`D`$, $`K`$ are connected, $`D`$, $`K`$ have at least two elements, and $`3\le r`$) says that the cubic correction over $`g_3(D)+g_3(K)`$, that is $`g_3(M)-g_3(D)-g_3(K)=\langle c_{r-3}(\mathcal S_D^*)\,e_1(y'_D),K\rangle`$, is

```math
\deg((c_1(\mathcal Q_D)-\alpha)\ast Y),\qquad
Y=\mathrm{Berg}(K)\cap_\mathrm{stab}
\mathrm{Crem}^*\mathrm{Berg}^3(D^*).
```

Here $`Y`$ is an effective balanced curve and its rays are indicators $`1_F`$ of proper flats of $`K`$. (By FSS Theorems 2.11 and 3.6, $`c_{r-3}(\mathcal S_D^*)\ast\mathrm{Berg}(K)`$ is this stable intersection of two effective weights, hence effective by FSS Corollary 2.12; it is two-dimensional, i.e. one-dimensional modulo the lineality line $`\mathbb R\mathbf 1`$, and is supported on $`\mathrm{Berg}(K)`$, whose two-dimensional cones are $`\mathbb R\mathbf1+\mathbb R_{\ge0}1_F`$ for proper nonempty flats $`F`$ of $`K`$. For a piecewise linear $`f`$ vanishing on $`\mathbb R\mathbf 1`$, balancing gives $`\deg(f\ast Y)=\sum_F w_F\,f(1_F)`$ with weights $`w_F\ge0`$.) Suppose a circuit $`C`$ of $`D`$ spans $`K`$. Fix $`a\in C`$ and extend $`C\setminus\{a\}`$ to a basis $`I`$ of $`D`$. Shift the piecewise-linear function $`c_1(\mathcal Q_D)-\alpha`$ by the linear function $`\sum_{q\notin I}z_q-z_a`$. The shift does not change the degree, and the new function vanishes on the constant line. At each ray $`1_F`$ its value is

```math
r_D(F)-|I\cap F|-\mathbf1_{a\in F}.
```

It is nonnegative, since $`(I\cap F)\cup(\{a\}\cap F)`$ is independent: its only possible circuit would be $`C`$, which is not contained in any proper $`K`$-flat. Therefore the degree on $`Y`$ is nonnegative and this element $`e`$ supports cubic induction.

For a 3-connected rank-five matroid the circumference theorem of Maia and Lemos (B. Maia Jr. and M. Lemos, *Matroids having small circumference*, Combin. Probab. Comput. 10 (2001) 349–360, Theorem 1.2; [restated by Lemos–Oxley, *An upper bound for the circumference of a 3-connected binary matroid*, Electron. J. Combin. (2023), Theorem 11](https://www.math.lsu.edu/~oxley/manoel-odd-ccts_5.pdf#page=7)) gives a spanning circuit ($`c(M)=r(M)+1`$) for every 3-connected matroid of rank at most five except $`U_{1,1}`$, $`F_7^*`$, $`AG(3,2)`$ (rank at most four) and the two binary spike deletions $`Z_5\setminus\{e,t\}`$ and $`Z_5\setminus t`$, where $`Z_5`$ is the rank-five binary spike with tip $`t`$. The nine-element exception $`Z_5\setminus\{e,t\}`$ already has $`d=4`$, so its cubic is its nominal penultimate coefficient. In the ten-element spike without its tip, use columns $`1,2,4,8,16,30,29,27,23,15`$ in $`\mathbf F_2^5`$, written as binary masks. The five columns $`2,4,8,16,30`$ form a rank-four circuit and their span omits column $`1`$, so use that column for $`e`$. Otherwise choose any element outside the spanning circuit. Such an element exists in the nontrivial 3-connected case because a circuit matroid has a 2-separation. In both cases $`C`$ is a circuit of $`D`$ and spans $`K`$. Induct on size, using rank at most four for the contraction. This proves all coefficients for $`r\le5`$.

For rank six the Lemos–Oxley circumference bound ([M. Lemos and J. Oxley, *On size, circumference and circuit removal in 3-connected matroids*, Discrete Math. 220 (2000) 145–157, Theorem 1.5](https://www.math.lsu.edu/~oxley/mljoap.pdf): a 3-connected matroid of rank at least six has a circuit of size at least six) provides a circuit of size at least six. A six-element circuit has rank five; choose $`e`$ outside its span. A seven-element circuit spans; choose $`e`$ outside the circuit. Again in both cases $`C`$ is a circuit of $`D`$ and spans $`K`$. Apply size induction with the rank-five result for the contraction. For direct sums there are only products of nonnegative linear, quadratic, and cubic coefficients as appropriate. This proves the cubic for $`d\le6`$.

## Prior work and what is new

* **Not new (inputs).** $`g_1=\beta`$, duality, multiplicativity and the 2-sum rule $`g_{A\oplus_2B}=g_Ag_B/t`$ (Speyer 2009; Fink–Speyer 2012, Prop. 9.1–9.2, Thm 9.3); $`g_d\ge0`$ (Berget–Fink, arXiv:2412.11759, Theorem E; also Eur–Fink–Larson, arXiv:2510.05207v2, Cor. 1.2); the permutahedral formula and effectivity statements (Fink–Shaw–Speyer, arXiv:2411.19521v2, Theorems 2.11, 3.6, 3.8, Cor. 2.12); the circumference theorems of Maia–Lemos (2001) and Lemos–Oxley (2000) cited above; standard 2-sum decomposition of connected matroids that are not 3-connected (Oxley, *Matroid Theory*, 2nd ed., §8.3).
* **Known special cases.** All coefficients are nonnegative for $`d\le3`$ (from $`\omega\ge0`$; recorded in M. Larson's 2026 lecture notes on K-theoretic positivity, Corollary 5.39), for matroids realizable over $`\mathbb C`$ (Speyer 2009), sparse paving (Ferroni–Schröter, arXiv:2208.04893, Thm 9.21), split (Gao–Xie, arXiv:2609.35550, Thm 1.1) and paving matroids (Wang, arXiv:2609.30597), and matroids whose proper-flat contractions are connected (FSS v2 Theorem 1.5 with $`\omega\ge0`$). Gao–Xie and Wang (September 2026) both state that the conjecture is open in rank four and higher.
* **What this writeup adds.** Given the packet's [quadratic](quadratic.md) and [penultimate](penultimate.md) theorems, all coefficients for $`d\le4`$ follow at once; the new step is the cubic: the sign of the correction term of identity (1) at $`i=3`$ whenever a circuit of $`M\setminus e`$ spans $`M/e`$, combined with the circumference theorems, which gives $`g_3\ge0`$ for $`d\le6`$ and hence all coefficients for $`d\le5`$.

## Reproducibility

The proof uses no computation; the only finite fact (the circuit $`\{2,4,8,16,30\}`$ of $`Z_5\setminus t`$ and that its span omits column $`1`$) is checked by hand: $`2\oplus4\oplus8\oplus16=30`$, and every vector in the span of these columns has its lowest bit $`0`$. Its inputs are tested by the bundled **SANITY-ONLY** replay [`checks/verify-quadratic-penultimate-small.py`](../checks/verify-quadratic-penultimate-small.py) (identity (1) in every degree on all matroids with at most seven elements; see [`checks/REPLAY.md`](../checks/REPLAY.md)). Matroids with $`d\ge5`$ have at least ten elements, so that replay does not reach the cubic of this note; the review report records an additional scratch check on $`Z_5\setminus t`$ and a few random binary matroids of rank five and six on 10–12 elements.
