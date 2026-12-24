# The ellipse maximizes planar convex-position probability for every sample size

Let $p_n(K)$ be the probability that $n$ independent uniform points in a planar convex body $K$ are all vertices of their convex hull.

**Theorem.** For every integer $n\ge4$ and every planar convex body,
\[
                        p_n(K)\le p_n(B_2^2),
\]
with equality precisely for ellipses. More strongly, Steiner symmetrization cannot decrease $p_n$; in a given direction the comparison is strict unless the chord midpoints lie on a line.

This is the upper side of the planar sampling problem. See [Bárány, Ann. Probab. 1999](https://doi.org/10.1214/aop/1022874826) and [Marckert–Rahmani, Mathematika 2021](https://doi.org/10.1112/mtk.12110) for context; the latter establish the five-point comparison and develop the conditional two-chain method on which we build. For disk probabilities see [Marckert](https://arxiv.org/abs/1402.3512). Our key observation is that the **sum over all chain assignments is one mixed volume**, by adding a coordinate square for each interior abscissa in a doubled space. No comparison for the six-point or higher triangle minimum is needed here. [Morin, §1](https://doi.org/10.1017/S0001867824000636) states the general two-sided planar conjecture and distinguishes it from known formulas for a disk or a fixed polygon.

## 1. Conditional chains

Fix the vertical chord direction. Put $m=n-2\ge2$, $f=m+1$ and $I=\{1,\ldots,m\}$. Condition on the sorted abscissae
$x_0<\cdots<x_f$ in the interior of the projection of $K$. Write $\Delta_{ij}=x_j-x_i$. The heights are conditionally independent uniform variables on their chords. Write $H(x)$ and $-J(x)$ for the upper and lower chord endpoints, so $H,J$ are concave and $w=H+J$ is the width. Let $c=(H-J)/2$ be the midpoint profile, and abbreviate evaluation at $x_i$ by a subscript.

Condition further on the two extreme heights. Subtract the affine line through them. At the interior positions the admissible heights lie in intervals $[-V_i,U_i]$, with $U_i,V_i\ge0$ and $U_i+V_i=w_i$. Assigning $U_0=U_f=V_0=V_f=0$ gives concave ceilings: resetting the endpoint bounds down to zero preserves concavity.

Given any such ceiling $U$ and $S\subseteq I$, let $C_S(U)$ be the Lebesgue volume of heights $0\le y_i\le U_i$ for $i\in S$ forming a concave piecewise-linear chain through $(x_0,0)$ and $(x_f,0)$; take $C_\varnothing=1$. Outside collinearities of conditional probability zero, the points are in convex position precisely when the points above the extreme line form the upper concave chain and the points below form such a chain after reflection. Thus the conditional probability times $\prod_{i\in I}w_i$ is
\[
             F(U,V)=\sum_{S\subseteq I}C_S(U)C_{I\setminus S}(V).    \tag{1}
\]

## 2. A single mixed volume

Let $L(U)\subset\mathbb R^m$ be the full chain polytope defining $C_I(U)$. Its orthogonal coordinate projection onto any subset $S$ has volume $C_S(U)$. Indeed restricting a chain preserves concavity; conversely interpolate omitted heights along the selected chain. The result respects the ceiling because the ceiling is concave.

We have Minkowski additivity
\[
                          L(U+U')=L(U)+L(U').                       \tag{2}
\]
The right-to-left inclusion follows by adding the inequalities. If $U+U'$ is strictly concave, at each node the upper bound and the zero-slope-drop equality cannot hold together: both neighboring heights are bounded by their ceilings. Nonnegativity of the heights is redundant given concavity and the zero boundary values. Thus at any vertex, where $m$ independent constraints must be active, each node either touches the ceiling or has zero slope drop. The chain is exactly the interpolation of the contacts and the two boundary points. It is the sum of the interpolations through the same contact set for $U$ and $U'$, both feasible by concavity. This proves (2) by convexity. For weak ceilings add an arbitrarily small strictly concave ceiling to $U'$ and take a limit, using boundedness and closedness of the inequalities. Positive homogeneity is immediate.

Write $Y=L(U)\times L(V)\subset\mathbb R^{2m}$ and let
$B_i=[0,e_i]\times[0,e_i]$ be the coordinate square in the two copies of coordinate $i$. For $s_i\ge0$,
\[
 \operatorname{vol}_{2m}\left(Y+\sum_i s_i B_i\right)
 =
 \left(\sum_{S\subseteq I}C_S(U)\prod_{i\notin S}s_i\right)
 \left(\sum_{T\subseteq I}C_T(V)\prod_{i\notin T}s_i\right).
\]
Indeed the Minkowski sum is a product, and adding a segment of length $s_i$ in coordinate $i$ increases volume by $s_i$ times the volume of the complementary projection. Iterating proves the expansion.

Extracting the coefficient of $\prod_i s_i$ therefore gives
\[
                   F(U,V)=\frac{(2m)!}{m!}
                         V_{2m}(Y[m],B_1,\ldots,B_m),              \tag{3}
\]
where $V_{2m}$ is polarized volume and $Y[m]$ denotes $m$ copies. In particular,
\[
                     F^{1/m}\ \text{is jointly concave in }(U,V).   \tag{4}
\]
In fact $Y$ is Minkowski-linear in the pair by (2). The generalized Brunn–Minkowski inequality for the displayed mixed volume is the [Alexandrov–Fenchel inequality](https://doi.org/10.1017/CBO9781139003858.010) iterated: the mixed terms with $k$ copies of $Y'$ and $m-k$ copies of $Y$ are log-concave in $k$, hence dominate geometric interpolation of the two ends. Expand the volume for $(1-t)Y+tY'$ by multilinearity. One may first thicken all arguments by small balls to ensure positive mixed terms and then use continuity.

## 3. Averaging the extreme heights and symmetrizing

Hold the widths fixed and vary the midpoint profile to $t c$ for $-1\le t\le1$. These bodies are convex since the two ceiling functions are convex combinations of the original ones and their reflected counterparts. The distribution of abscissae is unchanged. Let $\alpha,\beta$ be the deviations of the two sampled extreme heights from their respective chord midpoints. They are independent uniform on the fixed rectangle
\[
             R=[-w_0/2,w_0/2]\times[-w_f/2,w_f/2].
\]
Write $[a,b] (x)$ for affine interpolation of the values $a,b$ at $x_0,x_f$. Our interior ceilings after subtraction of the line are
\[
 U_i=w_i/2+t\big(c_i-[c_0,c_f] (x_i)\big)-[\alpha,\beta] (x_i),
                  \qquad V_i=w_i-U_i.                              \tag{5}
\]
By (4) the nonnegative function $F^{1/m}$ is jointly concave in $(t,\alpha,\beta)$. Therefore its $m$-th power integrated over $R$ has a concave $1/(m+2)$ power: apply ordinary Brunn–Minkowski to the sets of $(\alpha,\beta,z)\in R\times\mathbb R^m$ with $\|z\|\le F^{1/m}$. Concavity ensures the requisite inclusion of their Minkowski interpolations. The volume is a fixed ball-volume factor times the integral. The integrals are even in $t$, by replacing $(\alpha,\beta)$ with $(-\alpha,-\beta)$ and interchanging $U,V$. Consequently they are maximal at $t=0$.

Dividing by the fixed factors $w_0 w_f\prod_{i\in I}w_i$ gives the Steiner comparison at the chosen abscissae. Integrating proves the comparison for $p_n$.

## 4. Strictness by clustering the interior abscissae

Suppose $c$ is not affine in the projection interior. Choose $x_0<s<x_f$ there with $\delta=c(s)-[c_0,c_f] (s)\ne0$. Let
$x_i=s+\varepsilon z_i$ for $i\in I$, with fixed strictly increasing $z_i$ and $\varepsilon\downarrow0$. At these positions the two ceilings in (5) converge to common respective values
\[
 U_*=w(s)/2+t\delta-[\alpha,\beta] (s),\qquad V_*=w(s)-U_*.
\]

For a nonempty $S=\{i_1<\cdots<i_k\}$, let $G_S$ be the matrix on $S$ with entries
\[
 G_{ij}=\frac{\Delta_{0,\min(i,j)}\Delta_{\max(i,j),f}}{\Delta_{0f}}.
\]
Writing each chain as a sum of unit slope-drop tents gives $y=G_S d$, where $d\ge0$ are its slope drops at the selected sites. Then
\[
 C_S(U)=\det(G_S)\operatorname{vol}_k\{d\ge0:G_Sd\le U|_S\},
 \qquad
 \det G_S=\frac{\Delta_{0i_1}\Delta_{i_1i_2}\cdots
                        \Delta_{i_{k-1}i_k}\Delta_{i_k f}}{\Delta_{0f}} .
\]
For the determinant, from the last row upwards subtract from each row but the first the preceding row multiplied by $\Delta_{i_j f}/\Delta_{i_{j-1} f}$. This kills all earlier columns and the diagonal factors telescope.

Put $\gamma=(s-x_0)(x_f-s)/(x_f-x_0)>0$. Every entry of $G_S$ tends to $\gamma$, so the volume in $d$ tends to $U_*^k/(k!\gamma^k)$, by the simplex constraint $\gamma\sum d_i\le U_*$. Dominated convergence applies even at $U_*=0$: for small $\varepsilon$ all entries exceed $\gamma/2$ and the ceilings are uniformly bounded. Thus
\[
 \varepsilon^{1-k} C_S(U)\longrightarrow
           b_S U_*^k,\qquad
 b_S=\frac{\gamma^{1-k}}{k!}\prod_{j=1}^{k-1}(z_{i_{j+1}}-z_{i_j})>0 .
\]
This holds likewise for $V$ and the rescaled volumes are uniformly bounded in $(\alpha,\beta)$.

Let $W=w(s)$. After rescaling (1) by $\varepsilon^{2-m}$, the two terms with an empty chain vanish, and the limit is
\[
       P(U_*)=\sum_{\varnothing\ne S\subsetneq I}
                   b_S b_{I\setminus S}\,U_*^{|S|}(W-U_*)^{m-|S|}.
\]
It is a nonconstant polynomial in $U_*$ since it vanishes at $0,W$ and is strictly positive in between. Its average over $R$ is a nonconstant polynomial in $t$: the leading coefficient is multiplied by a nonzero power of $\delta$. This average is even and its $1/(m+2)$ power is concave by passing to the limit in §3. Hence the average is strictly larger at $t=0$ than at $t=1$: equality would force constancy on $[-1,1]$.

It follows that for sufficiently small positive $\varepsilon$ the comparison at these distinct abscissae is strict. It remains strict on an open neighborhood, since the profiles are continuous on the projection interior and the chain volumes and endpoint averages are continuous at distinct abscissae (alternatively use bounded convergence in the box inequalities). This neighborhood has positive probability. If instead $c$ is affine then the two bodies are related by an affine shear and translation, giving equality. This proves the claimed directional characterization.

## 5. The global maximum

By affine invariance, normalize a maximal-area inscribed triangle to a fixed triangle. The barycentric coordinates of every body point are bounded in absolute value by one, by maximality. Thus Hausdorff compactness and continuity of the uniform law in total variation imply that a maximizing body exists. Center it and normalize its covariance to $I_2$. In every direction the midpoint profile must be affine, or symmetrization would strictly improve the probability. Its mean and cross-moment with the abscissa vanish, so it must be identically zero. Therefore the body is invariant under reflection in every line through the origin and is a disk. Affine invariance gives exactly the ellipses as maximizers.

