# Near-full prismatoids with bounded excess of facets

Research draft. Proposed proof, pending independent review. This is a structure lemma, not by itself a sharp translated-hull bound.

## 1. Statement and conditioning convention

Let $N=n+1\to\infty$ and $r\ge1$ be fixed. Write $m=N+r$. Take a cone $D$ of dimension $N$, pointed and polyhedral, with $m$ facets and height $z$ positive off the origin, and write $K=D\cap\{z=1\}$. For $a+b=1$, $a,b\ge\eta>0$, define
$$
 G(v)=\min_{U,V\in D,\ U-V=v}(zU/a+zV/b),\qquad
 Z=\int_D e^{-z x}\,dx,\qquad
 \delta=\frac1Z\int_{\operatorname{span}D} e^{-G(v)}\,dv .
$$
This is the volume of the prismatoid $\operatorname{conv}(a K,-b K)$ divided by that of the cone cut at height 1, by radial integration. For the general upper bound $\delta\le1$, compare [Artstein-Avidan, Einhorn, Florentin and Ostrover, *On Godbersen's conjecture*, Theorem 5.2](https://arxiv.org/pdf/1408.2135#page=13); a direct proof is included below.

Use **analytic-center coordinates**. For irredundant facet forms $l_i\ge0$ on the cone, maximize $\sum_i\log l_i(p)$ on $K$ at $p_0$. This point is interior in the section and differentiation gives $\sum_i l_i/l_i(p_0)=m z$. Mapping into the coordinates $x_i=l_i/(m l_i(p_0))$ therefore gives
$$
 D=\{x\in\mathbb R_+^m:Ax=0\},\qquad z x=\sum_i x_i,\qquad
 A\mathbf1=0,\quad AA^\top=I_r,
 \tag{1}
$$
where the row basis was orthonormalized. Indeed the facet forms have zero joint kernel by pointedness and the image space contains $\mathbf1$.

**Theorem.** If $\delta\to1$, then, after passing to a subsequence and permuting the facets, one can choose a fixed set $B$ of $r$ coordinates so that
$$
 A_B\text{ has a nonsingular limit},\qquad
 x_B=L x_{B^c},\qquad L=-A_B^{-1}A_{B^c}.
$$
The rows of $L$, padded with zeros, converge strongly in $\ell^2$ to nonnegative rows of sum **at most** one. Each finite-stage row has sum exactly one. In particular the $N$ remaining facet inequalities cut out an enclosing simplex $\Sigma$ at height one with $|K|/|\Sigma|\to1$.

This is a bounded-excess, growing-dimension result about the actual facet coordinates of an enclosing simplex. It does not claim a quantitative stability rate. Compare [Fryš–Kotrbatý–Mouamine–Wang, §1.3](https://arxiv.org/pdf/2610.06806#page=5) on stability for related mixed-volume inequalities; the assertion here is specifically about this prismatoid and the limiting cone normalization (1). Neither that mixed-volume stability nor the sharp translated-hull bound is used as an input.

Here and below taking a subsequence is allowed from **any** initial sequence with $\delta\to1$. There is no assertion that the convergence is at a particular rate.

Use Lebesgue measure on $\ker A$ and let $X,Y$ be independent of density $e^{-z x}\mathbf1_D/Z$. This is the law of rate-one independent exponentials $E$ conditioned on $A E=0$, using the linear-fiber density there. The density of $A(E-\mathbf1)$ at zero is $Z$ by (1) and coarea. We record the uniform estimates we use.

* In fixed dimension $s$, an isotropic log-concave density of mean zero is bounded below by $c_s$ in a ball of radius $c_s$ about zero, bounded above by $C_s e^{-c_s |x|}$, and uniformly Lipschitz on a smaller ball. For a short proof, each one-dimensional projection is log-concave by Prékopa's theorem. Its two survival tails have exponential bounds by log-concavity and Chebyshev at $-2,2$, hence bounded fourth moment. The variance and mean conditions give first moments of both signs bounded below. Thus in every direction a half-space at distance $c_s$ has fixed positive probability inside a fixed large ball. There it contains a point of density uniformly bounded below. The convex superlevel set consequently contains a smaller centered ball. Integrating on the midpoints of this ball with any point $x$, using log-concavity and the exponential probability tails, gives the upper bound. The interior Lipschitz bound follows by concavity of the log and its bounded oscillation there.
* These facts apply to each orthonormal projection of $E-\mathbf1$ of bounded rank. The fiber integral is the continuous version on the interior of the support by log-concavity. In particular $Z\asymp_r1$. For $c\in\mathbb R^m$, $c\cdot(X-\mathbf1)$ has absolute moments of any fixed order $p\ge1$ bounded by $C_{r,p}\|c\|_2^p$: project $c$ to $\ker A$ and, if nonzero, append its normalized projection to the rows of $A$. The joint density upper bound on this slice gives the claim. This also gives
$$
 \sup_{m,i}\Pr(X_i\le u)=o(1)\quad (u\downarrow0).
 \tag{2}
$$
Indeed if the projected coordinate has norm below $\sqrt u$, use the second moment about 1; otherwise the density is $O_r(1/\sqrt u)$. In particular $\max_i |A_i|X_i=O_{\mathbb P}(1)$ and $\sum_i |A_i|^2 X_i^2=O_{\mathbb P}(1)$ by $\sum_i|A_i|^2=r$, writing $A_i$ for a column. Here $O_{\mathbb P}(1)$ means tightness.
* For any fixed number of coordinates with column norms tending uniformly to zero, their law under $X$ tends in total variation to independent rate-one exponentials, also with convergence of fixed moments. To see this, the density of the remaining centered projection $\sum_{i\notin J} A_i(E_i-1)$, for the deleted set $J$, has covariance $I_r-o(1)$ and the same local estimates with uniform constants. Its value at $-\sum_{j\in J} A_j(E_j-1)$ differs from its value at zero by $o(1)$ in $L^1$, by uniform boundedness and the local Lipschitz estimate. This factor, divided by its mean, is precisely the conditional density ratio. The same argument gives moments by truncation. The assertions are uniform over such choices, by the sequential criterion. Consequently weighted averages of fixed functions of $(X_i,Y_i)$ on such a tail obey the elementary law of large numbers when the absolute weights have bounded sum and maximum tending to zero: use the one- and two-index statements for mean and variance. Functions of polynomial growth are allowed, including indicators with parameters varying toward a limit and null limiting discontinuities under the product law.

## 2. An exact independent remainder

For $v\in\ker A$ choose deterministically a nonnegative solution $t(v)$ minimizing $\sum_i t_i$ subject to
$$
 A t=-A v^+,
$$
where $v^+,v^-$ are coordinatewise positive and negative parts. The choice can be measurable and homogeneous, with at most $r$ nonzero entries, by taking the first optimal basic solution; feasibility follows from $D-D=\ker A$. Then
$$
 U(v)=v^++t(v),\qquad V(v)=v^-+t(v)
$$
achieve $G(v)$. Put $v=aX-bY$, $M=\min(aX,bY)$ coordinatewise. Call the event $t(v)\le M$ **full**. Its probability is exactly $\delta$; on it
$$
 aX=U(v)+ab Q,\qquad bY=V(v)+ab Q,
 \tag{3}
$$
where $Q$ has the same law as $X$ independently of $v$. In fact the change from $(aX,bY)$ to $(v,M-t(v))$ preserves Lebesgue measure on the product of the kernel spaces (subtract first, then translate each fiber). On the full event the second variable ranges over $D$ independently, the exponent splits as $G(v)+z(M-t(v))/(ab)$, and the normalization gives the assertion. This proves $\delta\le1$, without any uniqueness assumption about the optimal vector.

In particular, when $\delta\to1$,
$$
 |A M|\le r\max_i |A_i| M_i\quad\text{with probability tending to one},
 \tag{4}
$$
since $AM=A t(v)$ and the selected $t$ is sparse. The vector $t(v)$ is a function of the **difference alone**, even in case of ties. This point will also be used in §5.

## 3. Elimination of diffuse columns

Sort the columns by decreasing length and take a subsequence so $A_i\to\lambda_i$ for each fixed $i$, and $a,b$ have interior limits $\bar a,\bar b$. Write
$$
 C=I_r-\sum_{i\ge1}\lambda_i\lambda_i^\top\succeq0.
$$
We prove $C=0$. Otherwise take a unit $\theta$ with $\theta^\top C\theta>0$. There is a tail $J=\{i>j_m\}$, $j_m\to\infty$ slowly enough, with $\sum_{i\in J} A_i A_i^\top\to C$ and $\max_{i\in J}|A_i|\to0$. This follows by diagonal choice and the ordering.

Using $Y$, form coefficients supported on $J$,
$$
 c_i=(\theta\cdot A_i)(g(Y_i)-\bar g),\quad
 g(y)=1-e^{-y},\quad \bar g=\mathbb E g(E_1).
$$
They have bounded $\ell^2$ norm and vanishing maximum. In probability,
$$
 d_X:=A\operatorname{diag}(c)X=o_{\mathbb P}(1),\qquad
 a\sum_i (\theta\cdot A_i)c_i X_i\,\mathbf1_{\{aX_i<bY_i\}}
 \ \longrightarrow\ \gamma>0.
 \tag{5}
$$
Indeed both statements follow from the weighted averages of §1. With $E,F$ independent rate-one exponentials,
$$
 \gamma=\bar a\,\theta^\top C\theta\ \mathbb E[(g(F)-\bar g)E\,\mathbf1_{\{\bar a E<\bar b F\}}]>0
$$
by strict positive covariance in $F$. Replacing the indicator in the sum by the near-tie indicator $|aX_i-bY_i|\le\varepsilon_m X_i$ with $\varepsilon_m\to0$, and taking absolute values of the summands, gives convergence to zero in probability.

We implement an exact conditional displacement. For a fixed $t>0$ keep $Y$ fixed and put
$$
 B_X=A\operatorname{diag}(X)A^\top,\qquad
 P_X=\operatorname{diag}(X)A^\top B_X^{-1},\qquad
 X'=X+t\left(\operatorname{diag}(c)X-P_X d_X\right).
 \tag{6}
$$
Then $AX'=0$. The following estimates justify both the displacement and the probability comparison.

1. $B_X^{-1}$ is tight. Indeed the expected trace of $\sum_{X_i\le u}A_i A_i^\top$ is arbitrarily small for small $u$, by (2); on trace at most $1/2$ we have $B_X\succeq u I_r/2$. Thus on sets of probability arbitrarily near one we may impose a fixed bound $H$ on
$$
 \|B_X^{-1}\|,\qquad \|\operatorname{diag}(X)A^\top\|_{\rm HS},\qquad
 |c\cdot(X-\mathbf1)|.
$$
The last bound uses independence of $X$ and $Y$ and §1. On the same sets impose $|d_X|\le\varepsilon_m$ for some sequence tending to zero, by (5). All bounds on these sets are uniform at fixed $H,t$ as $m\to\infty$.
2. The factors $X'_i/X_i=1+t(c_i-A_i^\top B_X^{-1}d_X)$ are $1+o(1)$ uniformly, hence positive. The map on $X$ for fixed $Y$ is injective on the indicated sets for all large $m$. Indeed $P_X$ is bounded there and is Lipschitz in Euclidean norm with constant depending only on $H$: use $\|B_X-B_{\widetilde X}\|\le\|X-\widetilde X\|_2$ and the difference of inverses identity. Since $X\mapsto d_X$ has Lipschitz constant $o(1)$, the perturbation of the identity in (6) has Lipschitz constant $o(1)$ there.
3. The logarithm of the absolute Jacobian on $\ker A$ is $t\sum c_i+O_{H,t,r}(1)$. In detail the ambient differential of the perturbation divided by $t$ is
$$
 \operatorname{diag}(c)-P_X A\operatorname{diag}(c)
 -(I-P_XA)\operatorname{diag}(A^\top B_X^{-1}d_X).
$$
Its operator norm is $o(1)$ and its Hilbert–Schmidt norm is bounded. Its range lies in $\ker A$, so its trace on that space equals the ambient trace. The middle term has rank at most $r$ and norm $o(1)$; the last diagonal has trace zero by $A\mathbf1=0$, and multiplication by $P_X A$ again gives bounded rank and vanishing norm. Expanding the log determinant on the kernel proves the formula (the terms of order at least two are bounded by a constant times the squared Hilbert–Schmidt norm). Also
$$
 z(X'-X)=t\sum_i c_i X_i
$$
since $\mathbf1^\top P_X=(AX)^\top B_X^{-1}=0$. Thus the log density change **plus** the log Jacobian stays bounded in absolute value. For each fixed $H,t$, an event of probability $o(1)$ stays of probability $o(1)$ when tested on $(X',Y)$ restricted to these sets, by change of variables for fixed $Y$. The bound need not be uniform in $t$. The formula applies on measurable restrictions by injectivity there and local smoothness and nonsingularity, or the area formula.

Write $M'=\min(aX',bY)$. The correction $tP_X d_X=o_{\mathbb P}(1)$ in Euclidean norm on the sets does not affect $\theta\cdot A M'$ by more than $o(1)$ there. For the uncorrected diagonal displacement, the error in using the indicator derivative of the minimum is bounded, after applying $\theta\cdot A$, by
$$
 ta\sum_i |\theta\cdot A_i||c_i|X_i\,
 \mathbf1_{\{|aX_i-bY_i|\le ta\|c\|_\infty X_i\}},
$$
which tends to zero in probability by (5) and its near-tie version. Hence $\theta\cdot A(M'-M)=t\gamma+o_{\mathbb P}(1)$ on the sets.

Choose $H$ and a further fixed bound $H'$ so the sets with $\max_i |A_i|(X_i+Y_i)\le H'$ have probability at least $3/4$ for large $m$. By (4) and the likelihood comparison, both $|AM|$ and $|AM'|$ are at most $2rH'$ there apart from probability $o(1)$, since the coordinate ratios tend uniformly to one. Taking $t$ fixed with $t\gamma>5rH'$ is a contradiction. Thus $C=0$, without any assumption that a putative diffuse covariance would have full rank.

It follows that the arrays of columns converge strongly in $\ell^2$ after zero padding, by convergence of squared norms.

## 4. The limiting conditional law and its one-sided coordinates

The limit columns span $\mathbb R^r$. Pick any finite basis of them, indexed by $B$. For large $m$ the corresponding matrix $A_B$ is invertible. With $L=-A_B^{-1}A_{B^c}$, write
$$
 X_B=\mathbf1+L(X_{B^c}-\mathbf1).
$$
Under the conditional law, $X_{B^c}$ consists of independent rate-one exponentials reweighted by
$$
 e^{-\sum_{i\in B} X_i}\mathbf1_{\{X_B\ge0\}}
 \tag{7}
$$
and normalized. This follows by linear coordinates on the kernel. The rows of $L$ converge strongly in $\ell^2$ to $l=-\lambda_B^{-1}\lambda_{B^c}$. Thus (7) has a limit given by the same formula using $\mathbf1+l(E_{B^c}-\mathbf1)$ for the basis coordinates; all centered series converge in mean square and almost surely for the limiting coefficients. Convergence of finite-stage sums is in mean square under the coupling by one infinite sequence of exponentials. There are no atoms at zero in the limiting basis coordinates, since each is either 1 or contains a nonzero exponential term. The limiting normalizer is positive: finitely many exponentials near 1 and a small centered tail give all coordinates strictly positive with positive probability. Bounded convergence in probability of (7) now proves convergence on every finite set. Denote the limiting random sequence again by $X$; all possible choices of basis give the same law. We use the same convention for $Y$. All coordinates are strictly positive almost surely.

For any fixed finite projection to coordinates, (3) along a further subsequence gives a coupling
$$
 X=\bar b Q+U',\qquad Y=\bar a Q+V',
 \tag{8}
$$
where $X,Y$ are independent with the projected limit law, $Q$ has that law independently of $(U',V')$, and $U',V'\ge0$. Indeed conditioning on fullness changes the original law by $o(1)$ in total variation, and nonnegativity gives tightness of all terms. One can take (8) jointly on all coordinates by diagonal extraction and tightness in countable products.

Two consequences will be used.

* For a single nonconstant coordinate $X_i$, it is impossible that all positive exponential moments be finite. Otherwise write $K_i(s)=\log\mathbb E e^{s X_i}$. The log moment generating function of the corresponding pair $U',V'$ equals $K_i(s)+K_i(t)-K_i(\bar b s+\bar a t)$. Convexity in $s$ at $t=-\bar b s/\bar a$ gives $K_i''(s)\ge\bar b^2 K_i''(0)>0$ for every real $s$. This contradicts $K_i'(s)\ge0$ as $s\to-\infty$.
* For every finite coordinate projection, its closed convex support $P$ (closed convex hull of the support) has a simultaneous coordinatewise minimum. First, $U'/\bar a$ and $V'/\bar b$ lie in $P$ almost surely on that projection. Indeed for any direction of finite upper support, independence in (8) gives the corresponding upper endpoint by subtraction, and these supporting inequalities characterize $P$. Every extreme point $x$ of $P$ belongs to the support of the projected $X$: here the law is log-concave by weak convergence of log-concave distributions, so its support is convex. Two extreme points $x,y$ can thus be approached simultaneously by independent $X,Y$ in (8). In this approximation all summands remain bounded by nonnegativity. Passing to a limit, extremality forces the shared component $Q$ to equal both $x$ and $y$. Therefore $P$ has at most one extreme point. Every strictly positive linear cost attains its minimum by compact sublevels in the nonnegative orthant, on a compact face having an extreme point of $P$. Thus the same point minimizes all such costs, giving the stated minimum.

Call a column **isolated** if it is not in the span of the other limit columns. It is then a unit vector perpendicular to all the others: apply $\sum_j\lambda_j\lambda_j^\top=I$ to a normal to their span. The isolated columns form a finite set $B_0$. Their coordinates are constant 1, by (7). For any nonisolated $i$, use a basis excluding $i$ in (7). Positivity of the normalizer and absolute continuity in this free exponential show $X_i$ is nonconstant.

On the orthogonal complement of the isolated columns, zero lies in the relative interior of the convex hull of a finite set of the remaining columns spanning that complement. Otherwise by separation (or compactness of the unit sphere applied to successive finite sets), there is a nonzero form $v$ on that complement with $v\lambda_j\ge0$ for all $j$ and $v\lambda_i>0$ for some nonisolated $i$. Use a basis excluding $i$. The identity $\sum_j\lambda_j(X_j-1)=0$ in the limiting law gives
$$
 (v\lambda_i) X_i\le v\lambda_i+\sum_{j\in B} v\lambda_j
 -\sum_{j\notin B\cup\{i\}}(v\lambda_j)(X_j-1).
$$
Under the unweighted product law the last, negatively signed, sum has exponential moments of all positive orders: for $s\ge0$ each log factor is $s v\lambda_j-\log(1+s v\lambda_j)\le (s v\lambda_j)^2/2$. Fatou passes the bound to the limit and (7) is bounded after normalization. This contradicts the first consequence of (8). A zero-dimensional complement needs no columns.

## 5. Finite cones are lattices

Fix such a finite spanning set $J_0$ in the complement, omitting the isolated columns, and enlarge it to any finite $J$ still omitting them. Write
$$
 H_J=\{u\in\mathbb R_+^J:\lambda_J u=0\}.
$$
This cone has a strictly positive point in its kernel space by the interior condition (assign small positive coefficients first); the assertion is vacuous for the empty set. We prove it is simplicial.

Take a finite family $(x^s,y^s)$ in $H_J\times H_J$ with common difference $v$. First make all coordinates strictly positive by adding a common small positive kernel vector to both entries of every pair. Extend vectors by zero on $B_0$. The matrix $A_{J\cup B_0}$ is surjective with a bounded right inverse for all large $m$. Apply a common linear correction $u\mapsto u-R_m A_{J\cup B_0}u$ using this right inverse, giving kernel vectors $x^s_m,y^s_m$ converging to the given ones, still with common difference. The corrected vectors are supported on $J\cup B_0$, positive on $J$ and possibly signed but $o(1)$ on $B_0$.

For fixed $T>0$ shift $(aX,bY)$ by each $(T x^s_m,T y^s_m)$. With probability tending to one all shifted pairs are nonnegative by (2), and all are full. Indeed on the nonnegative region the shifted density relative to the original is bounded by $\exp[ T z x^s_m/a+ T z y^s_m/b]$, bounded for fixed $T$ and family. By the common difference the selected minimizing $t_T$ is the **same vector** for all shifts. Let $M_T^s$ be the coordinatewise minimum for the shifted pair. Then
$$
 t_T\le M_T^s,\qquad A t_T=A M_T^s.
$$
Also, with probability bounded below we have simultaneously $|AM|$, $\max_i |A_i|M_i$ and all $X_i,Y_i$ on $J\cup B_0$ bounded by a common fixed constant independent of $T$, by (4) and §1. On these outcomes,
$$
 \left|A_{(J\cup B_0)^c}(t_T)_{(J\cup B_0)^c}\right|\le r\max_i |A_i|M_i
$$
by sparsity. Outside $J\cup B_0$ the shifted minima equal $M$.

Choose such outcomes, first let $m\to\infty$ for fixed $T$ and then $T\to\infty$, extracting on the finite coordinates of $t_T/T$. They are bounded by the corresponding minima divided by $T$. The isolated coordinates vanish in the iterated limit. Since $A M_T^s=AM+A(M_T^s-M)$, we obtain a common vector $t_*$ on $J$ with
$$
 0\le t_*\le\min(x^s,y^s),\qquad
 \lambda_J t_*=\lambda_J\min(x^s,y^s)\quad\text{for every }s .
$$
Remove the initial positive perturbation by another compact limit. Consequently the common pair $v^++t_*,v^-+t_*$ is a decomposition in $H_J$ dominated by each original pair. Domination here is coordinatewise, equivalently in the cone order for kernel vectors.

For all positive decompositions of any fixed kernel vector $v$, there is therefore a least pair: apply the finite intersection property inside the compact box given by any one pair. This is the vector-lattice property. For clarity, the least first component is the least upper bound of $0,v$, so translations and negation give all binary joins and meets. If $0\le u\le x+y$ in cone order with $x,y\ge0$, decompose $u=(u\wedge x)+(u-x)_+$, where $(u-x)_+\le y$. Iterating, any nonnegative vector dominated by a sum of nonnegative vectors splits into parts dominated by the individual summands. A dependence among distinct extreme rays would put a positive multiple of one ray below a sum of other rays, impossible by this splitting and extremality. Thus $H_J$ is simplicial.

Select independent defining facets of this simplicial cone in its kernel space, one coordinate per facet. They identify it with an orthant. The remaining coordinates, in number $r-|B_0|$, are given by an invertible column basis in the complement: injectivity of the selected coordinates on the kernel says exactly that the omitted columns are independent. The omitted coordinates are nonnegative linear functions of the selected ones. Moreover every index in $J\setminus J_0$ must be selected: its coordinate can vanish with all others strictly positive, using the spanning interior condition on $J_0$. Passing through an increasing exhaustion of the indices and a constant subsequence of omitted sets inside $J_0$ now gives a single basis $B$, including $B_0$, with
$$
 l=-\lambda_B^{-1}\lambda_{B^c}\ge0 .
 \tag{9}
$$

## 6. Row sums and the outer simplex

First each row in (9) is summable. Indeed (8) gives simultaneously on the free coordinates
$\bar a\bar b Q_i\le M_i=\min(\bar a X_i,\bar b Y_i)$. Thus each limiting row $l_j$ obeys
$$
 0\le \bar a\bar b Q_j\le
 \bar a\bar b + \sum_{i\notin B} l_{ji}(M_i-\bar a\bar b).
 \tag{10}
$$
All centered series here converge almost surely: for $Q$ by (7), for $M$ because the law on the two free sequences has bounded density relative to the product law, under which the minima are independent exponentials of mean $\bar a\bar b$. Apply the inequality first to partial sums.

If some row is nonsummable, the right side of (10) is negative with positive probability. Here are details taking account of the conditioning. Fix a finite initial block of the free indices so that for all summable rows the omitted total is below $1/8$. Keep both sequences nearly 1 on that block, with errors in each weighted sum arbitrarily small. On a larger finite following block take both sequences nearly zero, except for one large entry **in each sequence for each nonsummable row**, chosen at pairwise distinct indices with positive coefficient for the designated row. They exist since there are finitely many rows. The larger block can be long enough that its total weight in a specified nonsummable row is arbitrarily large. Choose the large entries, after fixing this block, so each nonsummable basis coordinate in both sequences computed through this block is above 2. All summable basis coordinates stay above $1/2$ since large entries only help. But the minima on this block remain arbitrarily small. Hence the indicated partial right side of (10) can be made less than $-1$. On the infinite remaining tail require that all the centered sums for both sequences and the minima are below $1/4$ in absolute value. This has positive product probability by square summability and Chebyshev with a sufficiently long block. All finite specifications are open and have positive product probability. Both reweightings (7) are then strictly positive, contrary to (10).

Write $c_i=\inf\operatorname{supp} X_i$ for free $i$. We have
$$
 c_i=\max\left(\{0\}\cup
 \{1-1/l_{ji}: j\in B,\ l_{ji}>0,\ l_{jh}=0\ (h\ne i)\}\right).
 \tag{11}
$$
Indeed singleton rows impose precisely these constraints, and for a value just above their maximum every other nonzero row can be satisfied strictly by making finitely many other free entries large, using summability for the worst possible downward contributions. Formula (7) gives positive probability. Thus only finitely many $c_i$ are positive. 
For every $i$ with $c_i>0$, swap it with a singleton basis row attaining (11). In limiting coordinates this substitutes $X_i=c_i+(1-c_i)X_j$ with $j$ the old singleton row. The pivots are independent and give another nonsingular column basis with nonnegative summable slopes. Every free coordinate now has lower endpoint zero, by (11) and the substitution. Use $B,l$ for this final choice. The law (7) and inequality (10) apply exactly as before.

For every **finitely supported** row, $\sum_i l_{ji}\le1$ now follows from §4 applied to its finite free support: the simultaneous zero is in the support, and $1+\sum_i l_{ji}(X_i-1)\ge0$ there. For an infinitely supported row we cannot simply pass to the limit in this support argument, because remote coordinates could be large. Instead, if $\sum_i l_{ji}>1$, apply (10) anew. On a finite block containing all finite supports and enough of row $j$ to have sum strictly above 1, take both sequences close to zero but positive, except for distinct large entries for each infinite row in each sequence, chosen outside the finite supports. Enlarge the block to contain all these designated indices and make the tail squared sums as small as desired. By summability the large entries can impose strict positivity in both copies of every infinite row regardless of the remaining tail. The finite rows are automatically strictly positive. The partial right side of (10) for row $j$ is strictly negative with a fixed margin since the minima are small on the entire block. A centered tail smaller than this margin has positive product probability by Chebyshev. This contradicts (10) again, proving all the row bounds.

It remains to check the enclosing simplex. In the finite-stage free coordinates the height coefficients are
$$
 h_i=1+\sum_{j\in B} L_{ji}.
$$
They are uniformly positive for large $m$ since $L\to l\ge0$ strongly in $\ell^2$. Using just nonnegativity of the free coordinates therefore cuts out a simplex $\Sigma$. By exponential radial integration, $|K|/|\Sigma|$ is the probability that all $L$-rows on the free vector $(E_i/h_i)$ are nonnegative. Put $h_i^\infty=1+\sum_j l_{ji}$. Then for each row
$$
 \sum_i L_{ji}\frac{E_i}{h_i}
 \ \longrightarrow\ 1-\sum_i l_{ji}+\sum_i\frac{l_{ji}}{h_i^\infty}E_i
 \quad\text{in mean square}.
 \tag{12}
$$
Indeed the centered part converges by strong $\ell^2$ convergence of the coefficients, whereas the finite-stage mean equals $1-\sum_i L_{ji}(h_i-1)/h_i$ by the exact row sum in (1); the last sum is a convergent $\ell^2$ inner product. Thus the residual constant in (12) is retained even if row mass escapes to small entries. The limit is strictly positive almost surely, since $\sum_i l_{ji}\le1$ and a zero row gives limit 1. This proves the volume claim and the theorem.
