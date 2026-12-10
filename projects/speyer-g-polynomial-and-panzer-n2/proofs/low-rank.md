# Coefficientwise positivity through rank or corank five

Write $`d=\min(r,c)`$. Duality allows rank $`r=d`$. The degree bound is $`d`$, the linear term is the beta invariant, and the nominal top term is nonnegative by the established $`\omega`$ theorem. Since every nonempty component has zero constant term, multiplication proves any low-degree claims about direct sums from the corresponding claims for their factors. A loop or coloop makes the polynomial zero.

## All coefficients if $`d\le5`$; the cubic if $`d\le6`$

For $`d\le4`$, the linear, top, [quadratic](quadratic.md), and [penultimate](penultimate.md) coefficients exhaust the polynomial. For rank five, it remains only the cubic. We recall the full cubic argument, which also treats rank six.

If $`M=A\oplus_2 B`$, its rank is $`r(A)+r(B)-1`$, and its polynomial is $`g_Ag_B/t`$. Any proper 2-separation of a connected matroid decomposes with both factors having fewer elements than $`M`$, and both ranks are at most $`r(M)`$. In the cubic above, each factor contributes either a cubic against a linear term or a quadratic against a quadratic. Induction therefore reduces the cubic for rank five or six to a 3-connected matroid on at least four points. Its single-element deletions and contractions are connected.

Put $`D=M\setminus e`$, $`K=M/e`$. The mixed formula (1) of the [quadratic proof](quadratic.md) says that the cubic correction over $`g_3(D)+g_3(K)`$ is

```math
\deg((c_1(\mathcal Q_D)-\alpha)\ast Y),\qquad
Y=\mathrm{Berg}(K)\cap_\mathrm{stab}
\mathrm{Crem}^*\mathrm{Berg}^3(D^*).
```

Here $`Y`$ is an effective balanced curve and its rays are indicators $`1_F`$ of proper flats of $`K`$. Suppose a circuit $`C`$ of $`D`$ spans $`K`$. Fix $`a\in C`$ and extend $`C\setminus\{a\}`$ to a basis $`I`$ of $`D`$. Shift the piecewise-linear function $`c_1(\mathcal Q_D)-\alpha`$ by the linear function $`\sum_{q\notin I}z_q-z_a`$. The shift does not change the degree, and the new function vanishes on the constant line. At each ray $`1_F`$ its value is

```math
r_D(F)-|I\cap F|-\mathbf1_{a\in F}.
```

It is nonnegative, since $`(I\cap F)\cup(\{a\}\cap F)`$ is independent: its only possible circuit would be $`C`$, which is not contained in any proper $`K`$-flat. Therefore the degree on $`Y`$ is nonnegative and this element $`e`$ supports cubic induction.

For a 3-connected rank-five matroid the [Maia–Lemos circumference theorem, as restated by Lemos–Oxley, Theorem 11](https://www.math.lsu.edu/~oxley/manoel-odd-ccts_5.pdf#page=7), gives a spanning circuit except for two binary spike deletions. The nine-element exception already has $`d=4`$. In the ten-element spike without its tip, use columns $`1,2,4,8,16,30,29,27,23,15`$ in $`\mathbf F_2^5`$, written as binary masks. The five columns $`2,4,8,16,30`$ form a rank-four circuit and their span omits column $`1`$, so use that column for $`e`$. Otherwise choose any element outside the spanning circuit. Such an element exists in the nontrivial 3-connected case because a circuit matroid has a 2-separation. In both cases $`C`$ is a circuit of $`D`$ and spans $`K`$. Induct on size, using rank at most four for the contraction. This proves all coefficients for $`r\le5`$.

For rank six the [Lemos–Oxley circumference bound](https://www.math.lsu.edu/~oxley/mljoap.pdf) provides a circuit of size at least six. A six-element circuit has rank five; choose $`e`$ outside its span. A seven-element circuit spans; choose $`e`$ outside the circuit. Again in both cases $`C`$ is a circuit of $`D`$ and spans $`K`$. Apply size induction with the rank-five result for the contraction. For direct sums there are only products of nonnegative linear, quadratic, and cubic coefficients as appropriate. This proves the cubic for $`d\le6`$.
