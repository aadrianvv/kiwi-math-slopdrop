# Exact finite graphs for weighted adjacency spread

Research draft, 12 December 2026. All graphs below are simple. For each fixed $0<s<1$ maximize
$$
s\lambda_1(G)-(1-s)\lambda_n(G)
$$
on graphs of order $n$. We address the finite-order question of [Hou and Lu, §8](https://arxiv.org/abs/2612.09339v2), using their phase theorem and local exclusion calculations. Write $s_0$ for their coexistence weight. The following claims concern sufficiently large $n$, with threshold allowed to depend on $s$.

**Theorem.** Every maximizer has the indicated form.

| Weight | Graph |
|---|---|
| $s\le 1/4$ | balanced complete bipartite |
| $1/4<s<s_0$ | H, a clique joined to a balanced complete bipartite graph |
| $s_0\le s<1/2$ | P, a clique A joined to an independent B, which is joined to an independent C, with no A–C edges |
| $1/2\le s<1$ | S, a clique joined to an independent set |

In particular **the finite problem selects P at coexistence**. For an exact size rule, take all integer part sizes summing to $n$ in the indicated family, retaining all ties for the largest objective on the symmetric quotient with diagonal $a-1,0,\ldots,0$ for clique size $a$, off-diagonal entries $\sqrt{n_i n_j}$ on prescribed joins and zero otherwise. Use positive sizes for the displayed nondegenerate families. Section 4 shows that the rule can be restricted to a bounded number of roundings of the continuous optimum for each fixed weight. The threshold is ineffective.

The ordinary spread case $s=1/2$ is the known theorem of [Breen, Riasanovsky, Tait and Urschel](https://www.math.mit.edu/~urschel/preprints/spread.pdf), cited as [4] in Hou–Lu. The endpoints $0,1$ are classical. [Zixuan He, Zenodo 25040496](https://doi.org/10.5281/zenodo.25040496) already gives the middle-phase graphon equality cases and transition isolation. We do not claim those. We include the short mass argument below to cover all weights and make clear the dependence on Hou–Lu. The finite step uses a separate test on **every individual vertex**, including types of vanishing density.

## 1. Which limits occur

Take any maximizing graphon, with top and bottom eigenvalues $\mu,-\tau$ and corresponding unit functions $f\ge0,g$. By Hou–Lu's Theorems 1.1–1.2 and supporting-line calculation in §6, its pair is one of their prescribed contacts, with $\mu+2\tau>1$. We record why their representative reduction can be applied to this graphon itself. Their Proposition 3.1 gives $f>0$ almost everywhere, the threshold rule for $K=sff^T-(1-s)gg^T$, and
$$s\mu f^2+(1-s)\tau g^2=m(s).$$
The zero set of $K$ is null. Otherwise one could change the kernel there symmetrically in one direction on a positive-measure set, preserving the weighted test value. Both test functions would still be extreme eigenfunctions by equality, impossible since the change in the image of $f$ is nonzero and vanishes on a positive-measure set. To ensure the latter, restrict the change to the square of a proper measurable subset carrying positive measure of the chosen set, possible by exhausting the space from within.

The graphon is binary. As in their proof partition by $h=\sqrt{(1-s)/s}\,g/f$ into the clique $|h|<1$ and the two independent classes $h>1,h<-1$. On one such class $U$ vary the measure by a density $1+\epsilon r$, where $r$ is bounded, supported on $U$ and orthogonal to $1,f^2$ there, also to $g$ in the clique case. Both test functions stay unit. The change in either Rayleigh quotient has zero linear term by the eigenfunction equations. The quadratic term is zero for an independent class and is $(\int rf)^2$ for the top function and zero for the bottom one on a clique. Thus the top quadratic term must vanish, and the eigenfunction equations persist unchanged. In particular
$$\int_U W(x,y)f(y)r(y)\,dy=0\quad\text{for a.e. }x.$$
By separability and density (project bounded functions off the bounded constraints), the columns restricted to $U$, multiplied by $f$, belong to the span of those two or three constraints. Thus the rows on $U$ span at most that dimension, by finite rank and $f>0$. On each independent class the rows are nested by the threshold rule, and nonempty by $\mu f>0$. Distinct nested nonempty indicators are linearly independent in every finite selection. For a clique class of positive measure, order any finite selection of distinct rows by increasing $h$. Each consecutive difference is nonzero and vanishes on the clique. The differences have disjoint supports up to null sets since at each fixed column $y$ the threshold $1-h(x)h(y)>0$ can switch at most once in this order. The first row is one on the clique, so it is independent of the differences. This proves linear independence here too. This bounds the number of row types by two on either independent class and three on the clique.

Consequently the actual graphon falls under the seven-type enumeration of Hou–Lu §4. Their forbidden supports, local exclusions in Appendix A (proof of Proposition 4.3), and Lemma F.1 apply directly after merging twins. They exclude every other connected support and unbalanced H. The active support is connected by their §3.2. The strict radial minimizations in §5 and supporting points in §6 now give precisely B (balanced complete bipartite), H, P or S as listed, allowing both H and P at $s_0$. All active scores are strict and both extreme eigenvalues simple by their Lemmas 3.3 and 3.5.

## 2. A test for a single vertex

Along any convergent subsequence of finite maximizers, the limit is maximizing by graphon compactness and spectral continuity. Relabel to converge in cut norm. Since the limit is a finite binary pattern, convergence is in $L^1$ by summing on its rectangles, hence in $L^2$. The unit step eigenfunctions $f_n,g_n$ converge in $L^2$ after choices of signs by operator norm convergence and simplicity. They are uniformly bounded by their eigenfunction equations. Relabeling can split vertex cells, which causes no issue below.

For the limit types $j$ of masses $w_j$, put
$$
v_j=w_j\left(\sqrt{\frac{s}{m\mu}}f_j,\sqrt{\frac{1-s}{m\tau}}g_j\right),\qquad m=m(s).
$$
For each active row the sum over its neighbors has length one by the ellipse identity. Consider **any** sequence of vertices. Pass to limits of the fractions $t_j$ of each type in their neighborhoods. Their two eigenfunction coordinates converge by the equations to
$$
F=\sum_j t_j w_j f_j/\mu,\qquad D=-\sum_j t_j w_j g_j/\tau .
$$
We claim $t$ maximizes $|\sum t_jv_j|^2$ over the cube, hence is binary by strict convexity in each coordinate.

Indeed rewire the chosen vertex to any union of types, to accuracy $o(n)$ in measure times $n$. Each type is distinguishable by its pair $(f_j,g_j)$ by strict threshold and absence of twins, so assigning each vertex to its nearest pair gives the required approximation. For a test function $f_n$ replacing the single coordinate $F_n$ by a bounded $u$, the change in normalized Rayleigh quotient multiplied by $n$ is
$$
2uR-2\mu_n F_n^2-\mu_n(u^2-F_n^2)+o(1),
$$
where $R$ is the new neighbor sum of $f_n$ divided by $n$, and $\mu_n=\lambda_1/n$. This follows by expanding the numerator and dividing by $1+(u^2-F_n^2)/n$. Taking $u=R/\mu_n$ gives $R^2/\mu_n-\mu_n F_n^2+o(1)$. For the bottom use the negative adjacency matrix. The combined improvement tends to $m$ times the difference of squared lengths, proving the claim by maximality and convexity. Thus all limit coordinates are obtained from longest subset sums.

## 3. Enumerating longest sums

Use lower-case letters for the vectors of parts A, B, C. The first coordinates are positive.

* For balanced bipartite the singleton sums are unit and the full sum has squared length $4s$. At $1/4$ the extra full row has $D=0,F>0$, so joins all types including itself.
* For H the clique vector $a$ is horizontal since the least eigenfunction is antisymmetric on B,C (the other negative eigenvalue in units of $\tau$ has magnitude $(k-1)/(k+1)<1$, $k=\mu/\tau$). Adding $a$ strictly increases length. Among sums including it only $a$ alone is not an active row, and is shorter than the full horizontal sum.
* For S the rows are $a+b,a$. Write $k=\mu/\tau>2+\sqrt3$ when $s>1/2$. By the eigenfunction equations $a=\operatorname{diag}((k-1)/k,-(k-1))(a+b)$ using the masses in Hou–Lu (5.4). Both rows are unit. Solving gives $|b|^2-1=-(k^2-4k+1)/(k-1)^2<0$.
* For P the rows $a+b,a+c,b$ are unit. The vertical coordinates of $a,c$ have the same strict sign, opposite to $b$, by the eigenfunction equations at the endpoints. Hence $a,c$ individually are shorter than $a+c$. The full sum beats $b+c$ by $2a\cdot c>0$ in squared length. It remains to show that the full sum is shorter than $a+b$.

For P write $X,Y,Z$ for the masses divided by $\tau$ as in Hou–Lu (5.3), with $5/2<k<2+\sqrt3$. Then
$$
a+b=\operatorname{diag}(k/(k-X),1/(1+X))b,\qquad
c=Z\operatorname{diag}(1/k,-1)b .
$$
From the two unit norms the squared horizontal component of $b$ is
$(k-X)^2(X+2)/((k+1)(kX+2k-X))$. Substitution gives
$$
|a+b+c|^2-1\le Z\left(-\frac{2X}{kX+2k-X}+Z\right)<0.
$$
Indeed $X\ge k-1$ makes the positive fraction at least $2/(k-1+2k/(k-1))>0.36$ (check the endpoints by convexity, using $k\le15/4$). From Hou–Lu Appendix E, Table 3, $u\le0.093$ for $k\le3$, and $u\le0.043$ above 3. In either range $Z=(k-1)u/((1-u/k)(1-ku))<0.30$.

By compactness the eigenfunction pairs of **all** vertices are uniformly close to this finite list. Every pair of distinct vertices with positive score must be joined, and every pair with negative score unjoined, by the Rayleigh test changing that edge alone. All limiting score signs are strict, including those of the extra full row at $1/4$. Thus the finite graph has exactly the asserted pattern, allowing H at $1/4$ and either H or P at $s_0$. This argument excludes any infinite exceptional subsequence. The case $1/2$ uses the ordinary spread theorem cited above.

## 4. Selection at coexistence and rounding

For part proportions $w$ near one of the indicated optima let $L(w)$ be the graphon objective of that pattern. Write $L_n(w)$ for the normalized quotient objective with the clique diagonal reduced by $1/n$. At positive sizes near these optima the additional eigenvalues from within parts ($0,-1$ before scaling) cannot be extreme. By simplicity,
$$
L_n(w)=L(w)-d(w)/n+O(n^{-2}),\qquad d(w)=s w_A f_A^2-(1-s)w_A g_A^2 .
$$
This is first-order symmetric eigenvalue perturbation. The expansion holds locally with derivatives by analyticity. For H near zero clique mass use the characteristic polynomial, which is polynomial in the masses and diagonal correction, with simple selected roots there too. At zero mass the extra diagonal eigenvalue is immaterial.

Here are numerical enclosures with rational justification. At coexistence the two contacts obey
$$
.441<s_0<.443,\quad 2.28<k_H<2.31,\quad 2.8<k_P<2.9,\quad .05<u_P<.06 .
$$
The first bound also follows from He's isolation. For a direct check run [verify.py](verify.py). It brackets the root of $N_u=0$ by bisection and compares the normal $N_k/(N-(k-1)N_k)$ with both test weights, using Hou–Lu (6.5). The normal increases along the contact branch and $u$ decreases by Appendix E. At both trial weights $k$ lies strictly between 2.8 and 2.9, on the path arc since $k_c<2.8$ by their Appendix G. The script bisects that interval again and compares the resulting path value with $G(s)$ by clearing the square root. The join ratio bounds follow by substitution into (6.3).

For H the squared top eigenvector mass on the clique is $(k_H^2-1)/(k_H^2+1)$ by the two-part symmetric quotient on the clique and its complement. Hence $d_H>.29$. For P, suppress the subscript P. The top and bottom squared eigenvector masses on A are respectively
$$
\frac{X}{X+(k-X)^2(1+ZY/k^2)/Y},\qquad
\frac{X}{X+(1+X)^2(1+ZY)/Y}.
$$
These follow by eliminating B and C in the eigenfunction equations. The enclosures and (5.3) imply $1.89<X<2.03$, $1.18<Y<1.37$, $0<Z<.15$, $k-X>.86$. Thus the first fraction is below $.80$, the second above $.16$, giving $d_P<.27$. Rounding the interior P optimum loses only $O(n^{-2})$ in $L$ by stationarity. Every competing H sequence tending to its contact has $L_n\le m(s_0)-(d_H+o(1))/n$, strictly worse. This proves selection.

For H let $x,y,z$ denote the actual proportions and $v=yz$. Locally $L$ increases in $v$ at fixed $x$. Indeed at the balanced contact divide masses and eigenvalues by $\tau$ and differentiate in the rescaled product. The quotient polynomial is
$$
p(t)=t^3-Xt^2-[X(Y+Z)+YZ]t-XYZ.
$$
Here $Y=Z=1$, $X=(k-1)(k+2)/(k+1)$, with roots $k,-1,-(k-1)/(k+1)$. Differentiation gives
$$
\frac{s(k+X)}{(k+1)(X+1)}+\frac{(1-s)(1-X)}{(k+1)(k-X)}
=\frac{-2k^3+k^2+8k+1}{(k+1)(k^2+6k+1)}>0
$$
by (6.3) and $1\le k\le2.31$ (the numerator is concave there). The sign persists for $L_n$, so integer sizes of the independent parts differ by at most one.

At $s=1/4$, $d(x,y,z)/x$ tends to one as $x\to0$, $y,z\to1/2$. This follows from the clique equations $\mu f_A=\sum w_j f_j$, $-\tau g_A=\sum w_j g_j$, whose right sides tend to one and zero. The $O(n^{-2})$ remainder in the expansion is $O(x n^{-2})$ here since it is analytic and vanishes at $x=0$. Consequently a nonempty clique costs at least $(1-o(1))/n^2$ in normalized value relative to $1/2$. The balanced complete bipartite graph loses at most $(1/4+o(1))/n^2$ even at odd orders. This settles the first transition.

Finally each interior optimum used in the theorem has negative definite Hessian in the independent mass coordinates.

* In balanced H the Perron root is $(1+x+\sqrt{1+10x-7x^2})/4$ and $\tau=(1-x)/2$. The curvature in $x$ is strictly negative. In the imbalance coordinate $y-z$ it is strictly negative by the product calculation, with zero mixed derivative by symmetry.
* For P use $(k,u)$ as smooth coordinates by (5.3). The inverse reads $k=\mu/\tau$, $u=1-(k-1)\tau/w_A$. The objective is $(sk+1-s)/N(k,u)$, whose Hessian at stationarity is a negative multiple of that of $N$, positive definite by Hou–Lu Appendix E and Lemma F.2.
* For S the objective is $((2s-1)x+\sqrt{4x-3x^2})/2$, strictly concave with strictly negative second derivative.

Hence a displacement of Euclidean length $r$ in proportions loses at least $c_s r^2$ in $L$ near the optimum. The variation in the first correction is $O_s(r/n)$ and rounding to nearby integer sizes costs $O_s(n^{-2})$ in the leading term. Comparing with this rounding yields $r=O_s(1/n)$ for every maximizing choice. In particular the unnormalized optimum is $n m(s)-d(w_*)+O_s(1/n)$ at the selected contact $w_*$, with zero correction in the bipartite phase.

## 5. Uniform patterns and the finite transition

Two refinements follow. First, on every compact subinterval of $(0,1)$, **all** maximizers for sufficiently large $n$ are among H, P, S and complete bipartite graphs, uniformly in the weight. Here only the pattern is asserted, without the balance or rounding rules. Indeed along a putative countersequence take a converging subsequence of weights. The limit graphon maximizes the limiting objective since normalized eigenvalues are bounded. The single-vertex calculation uses the actual weights before taking limits and therefore still applies. The only additional check is at $s=1/2$. In the split calculation $k=2+\sqrt3$, and there is a third unit sum $b$. With a suitable sign of $g$,
$$
a+b=(\cos(\pi/12),\sin(\pi/12)),\qquad b=(\sin(\pi/12),\cos(\pi/12))
$$
by the same diagonal relation there. If two rows have response vectors $r,t$ (their unit subset sums), the score has the sign of $r_1t_1/k-r_2t_2$. Thus the extra row $b$ has negative score with itself and $a+b$, positive score with $a$. This gives exactly the P pattern when the extra row occurs.

Second, near $s_0$ there is exactly one finite transition $s_n$, with H winning below it and P above it. Write $M_H,M_P$ for the smooth graphon contact values along the two locally maximizing branches, and $d_H,d_P$ for the corresponding diagonal corrections. Then
$$
s_n=s_0-\frac{d_H(s_0)-d_P(s_0)}{M_P'(s_0)-M_H'(s_0)}\frac1n+O(n^{-2}).
$$
In particular the transition moves to the left. At $s_n$ both patterns occur.

To see this, choose two small closed neighborhoods of the respective contact masses in their own simplices, contained in the interior. By the Hessian argument the locally maximizing masses depend smoothly on $s$ near $s_0$. The contact slopes are $\mu-\tau$, strictly larger on P by Hou–Lu §6. Shrinking the neighborhoods gives a positive gap separating the slopes of **every** P candidate there from **every** H candidate there, persisting for the finite quotient matrices by continuity. All global finite maximizers lie within these two neighborhoods for $|s-s_0|$ small enough and $n$ large enough. Otherwise take $s\to s_0$, $n\to\infty$ and apply the uniform vertex argument at $s_0$, which also gives convergence of the identified proportions.

The normalized upper envelopes over integer sizes in the two neighborhoods are continuous piecewise linear functions. Their difference P minus H increases strictly by the slope separation. Each envelope is $M_i(s)-d_i(s)/n+O(n^{-2})$ uniformly by the same quadratic-loss and rounding estimates on sufficiently small fixed neighborhoods. The difference therefore changes sign once, within $O(1/n)$ of $s_0$. Taylor expansion at $s_0$ gives the formula.

## Scope and priority

The finite theorem uses the cited graphon arguments, including Hou–Lu's algebraic certificates, as inputs. We have not independently replayed those certificates. The additional script checks only the transition brackets used here. On 12 December 2026 a search of 2026 arXiv math.CO titles, Zenodo and DataCite for weighted spectral spread, and GitHub repository README searches for that phrase and the arXiv identifier located the graphon work credited above. We found no prior all-fixed-weight finite classification in those searches. This is a limited priority check.
