# The sharp Fáry–Rédei bound at fixed excess in large dimension

Research draft. Proposed proof, pending independent review. The argument here is self-contained apart from standard convex geometry, linear algebra and probability; it does not need any conjectural stability theorem for difference bodies.

## 1. Result

Let $r\ge0$ be a fixed integer and $0<\eta\le1/2$. There exist $n_0(r,\eta)$ and $c(r,\eta)>0$ with the following property. Let $n\ge n_0(r,\eta)$, $N=n+1$, and let $K$ be a full-dimensional polytope in dimension $n$ with at most $N+r$ vertices. Let $S$ be any maximum-volume simplex in $K$, with centroid $p$. Then **simultaneously** for $\eta\le a\le1-\eta$, $b=1-a$,
$$
 \frac{|\operatorname{conv}(a(K-p),b(p-K))|}{|K|}
 \le \left(1-c(r,\eta)\left(1-\frac{|S|}{|K|}\right)\right)
 M_n(a),\qquad
 M_n(a)=\max_{0\le j\le n}\binom nj a^j b^{n-j}.
 \tag{1}
$$
In particular there is strict improvement on the simplex value for every nonsimplex in this range. At $a=1/2$, dilating by two gives the original sharp upper bound $\binom{n}{\lfloor n/2\rfloor}$ for the hull with the reflection about a suitable center.

This treats [Artstein-Avidan, Einhorn, Florentin and Ostrover, *On Godbersen's conjecture*, (4), Conjecture 1.2 and Lemma 2.1](https://arxiv.org/pdf/1408.2135) at fixed excess and sufficiently large dimension. We do not assert (1) in arbitrary dimension, at arbitrary excess, or uniformly as $a$ approaches 0 or 1. The constants are not effective here. The center is **not** required to be $g_K$.

The mechanism is a stability estimate for the volume of a prismatoid. The ordinary upper bound on that volume is known; see [the same paper, Theorem 5.2](https://arxiv.org/pdf/1408.2135#page=13) for the prismatoid and Theorem 1.5 for the general, not optimally translated, hull bound. The main work is to force a uniform deficit. Away from simplices we use a Gale pivotal-coordinate estimate, then near-order-preserving projections onto complementary faces. At small defect a separate first-order argument uses capacities of a finite packing problem and a random partition. Neither a fixed-size compactness argument alone nor an unscaled $o(1)$ error would give (1).

**Nearby results.** [Kotrbatý and Mouamine, Theorem 1.1](https://arxiv.org/pdf/2607.20387#page=2) give the Godbersen mixed-volume inequality and its equality statement for polytopes. [Fryš, Kotrbatý, Mouamine and Wang, Theorems 1.2 and 1.5](https://arxiv.org/pdf/2610.06806#page=2) give the equality characterization for general convex bodies and the higher-order mixed-volume theorem. In particular the upper coefficient bound in (5) below is not new: it follows by summing adjacent mixed-volume bounds. It is the translated **projection** in (4), involving the actual labels and not just the ranks, which remains to be controlled. Compare [Fryš and Kotrbatý, Theorem 1.9, Conjectures 1.11 and 9.3](https://arxiv.org/pdf/2609.08612#page=5) for higher-order unbalanced joins. We address only the ordinary two-body question in the specified regime, and none of those recent results is used as an input.

### Coordinates

First take $S$ on vertices of $K$ and work in the affine hyperplane $\{z=1\}\subset\mathbb R^N$, $zx=\sum_i x_i$, with $S=\operatorname{conv}(e_i)$, $p=\mathbf1/N$. Write the other vertices $q_1,\ldots,q_r$, reducing $r$ as needed; it suffices to prove the assertion separately for each of finitely many excesses. Thus $V=[I\mid Q]$ is the matrix of all $N+r$ rays. Every absolute maximal minor is at most 1, by maximality. In particular every $|q_{ij}|\le1$. Set
$$
 D=\operatorname{cone}(V),\qquad
 Z=\int_D e^{-zx}\,dx=\frac{|K|}{|S|},\qquad
 d_j=\sum_i q_{ij}^-,\quad d=\max_j d_j
$$
where $q^\pm$ are the nonnegative parts, $q=q^+-q^-$. The integral identity follows by radial integration, or by triangulation with a simplex contributing its absolute determinant. A simplex, including $r=0$, can be treated directly by the binomial calculation below. Assume $r>0$. We will use
$$
 1+d\le Z,\qquad Z\le1+O_r(d)\text{ if }d\le1. \tag{2}
$$
Indeed one extra point $q_j$ adds exactly $d_j$ by pyramids over the visible facets of $S$. For the upper bound add the extras one by one. For each visible triangulated facet with $N-1$ columns $U$, the new determinant is bounded by $\sum_i q_{ij}^-|\det[U,e_i]|$: all $e_i$ lie on the side of the facet opposite to $q_j$. For fixed $i$, the sum of those absolute determinants is bounded by the sum of all absolute maximal minors of the old configuration. This last sum is at most $\prod_l(1+\|q_l\|_1)$ over the old extras, by expansion along the extra columns, hence at most $4^r$.

We assume generic position initially: all maximal minors are nonzero, and any nonconstant linear form on the rays cannot assume prescribed binary values on more than $N$ of them. These conditions exclude only proper algebraic exceptional sets in the hyperplane; for a nonconstant binary prescription on $N+1$ points this follows by assigning $N$ independent points and choosing the other point freely (or by first working before normalizing $S$). Ties in the choice of $S$ and degeneracies are handled at the end.

All uniform estimates below are for $r,\eta$ fixed. In sequential arguments $a$ may vary, always in $[\eta,1-\eta]$.

## 2. Rank and projection

For $w\in\mathbb R^N$ let
$$
 G(w)=\min_{u,v\in D,\ u-v=w}\left(\frac{zu}{a}+\frac{zv}{b}\right),
 \qquad C=\operatorname{conv}(aK,-bK),\qquad
 \delta=Z^{-1}\int_{\mathbb R^N}e^{-G(w)}\,dw.
$$
This is the gauge of $C$. Its linear pieces have differentials $h$, one for each facet of $C$. Put $\beta=a z+ab h$. The facet labels $\beta$ are the extreme points of the order interval $0\le\beta V\le1$, by polarity. Except for $\beta=0,z$, the active rays form a basis $T$ of $N$ columns of $V$ on which $\beta$ takes its prescribed binary values. Let $s$ be the number of ones and put $\theta=\beta\mathbf1$. On this piece, $w=U(w)-V_-(w)$ with $U(w)$ a nonnegative combination of the 1-rays and $V_-(w)$ of the 0-rays. These are the unique minimizers there: equality in the supporting inequalities requires the indicated faces. Write $P_T$ for projection onto the span of the 1-rays along the span of the 0-rays, so $U(w)=P_T w$. We include the prescription in the notation $T$ when needed. On the constant pieces $s=\theta=0,N$ respectively and the minimizers are also unique in the obvious way.

Give these pieces masses from $Z^{-1}e^{-G}dw$. A nonconstant piece has mass
$$
 \mu_T = c_T a^s b^{N-s},\qquad c_T=|\det T|/Z, \tag{3}
$$
and a constant piece has this form with $c_T=1$. Conditional on a nonconstant piece, the positive coefficients of $U,V_-$ in those bases are independent exponential variables with respective means $a,b$. This follows by changing variables in the integral. Let $C_s$ denote the sum of $c_T$ at rank $s$.

Projection along $p$ to $\{z=0\}$ gives the hull in (1). A pyramid to a facet of normalized form $h$ contributes projected area equal to $N$ times its volume times $|h p|$ in coordinates with heights measured by $z$; the same Jacobian relates volumes of $K,S$ to their cone volumes. More explicitly, the cone volume of $K$ cut off at height 1 is $|K|/(N\|z\|)$ and the projected area of a facet with pyramid volume $B$ is $N B\|z\||h p|$, by adjoining $p$ to a tangent parallelepiped. The two boundary coverings give
$$
 \frac{|\operatorname{conv}(a(K-p),b(p-K))|}{|K|}
  =\frac1{2Nab}\sum_T\mu_T |\theta-Na|. \tag{4}
$$
The same formula with $\theta=N\beta x$ at $x\in K$ proves convexity in the center. For $S$, $\theta=s$ and the weights give $\nu_s=\binom Ns a^s b^{N-s}$. Then (4) equals $M_n(a)$ by telescoping the binomial upper tail at $\lfloor Na\rfloor$.

We need the bounds
$$
 Z^{-1}\binom Ns\le C_s\le \binom Ns. \tag{5}
$$
For the lower bound slice $C$ at $z=t-b$. Its slice, up to translation into a common hyperplane, is $taK+(1-t)b(-K)$. Thus $\delta=N\int_0^1|taK+(1-t)b(-K)|\,dt/|K|$. Expand by the mixed-volume polynomial and integrate the monomials. This gives $\delta=\sum_{j=0}^n a^j b^{n-j} V(K[j],-K[n-j])/|K|$. Multiply by $a+b=1$ and use monotonicity under $S\subset K$ coefficient by coefficient, comparing with the simplex expansion $\delta(S)=1$. The degree-$N$ monomials are independent on $a+b=1$. This proves the first bound.

Here is a positive decomposition for the second bound, to need no equality or stability input about mixed volumes. Take independent $X,Y$ in $D$ with joint density
$$
 (ab)^{-N} Z^{-2}\exp(-zX/a-zY/b).
$$
In the product cone optimize $zq$ subject to $q,X-q,Y-q\in D$. This finite linear program has dual minimizing $\alpha X+\beta Y$ over $\alpha,\beta,\gamma=\alpha+\beta-z\in D^*$, the cone of nonnegative forms on $D$. The cells of linearity are the normal cones of dual vertices, with signs chosen for minimization. They cover $D^2$ up to null sets. Their generators are $(v,v)$ when $\gamma v=0$, $(v,0)$ when $\alpha v=0$, and $(0,v)$ when $\beta v=0$, for columns $v$ of $V$; this follows directly from the defining inequalities for the dual.

Cells with $\gamma=0$ correspond precisely to the facet labels above: they are the direct sums of the diagonal copy of $D$ and the two single-copy faces from the piece. In $(w,q)$ coordinates they are
$$
 (X,Y)=(U(w)+q,V_-(w)+q),\qquad q\in D.
 \tag{6}
$$
This has Jacobian one since $w=X-Y$ and $q$ is a translate of $Y$ for each $w$. Their joint mass is $\delta$; on their union $w$ has law $e^{-G}dw/(Z\delta)$ and independently $q$ has law $\mathbf1_D e^{-zq/(ab)}dq/((ab)^N Z)$. We call their union the full event. Equivalently $X-U(X-Y)\in D$ there, and conversely that condition gives (6) away from walls. In particular the density of $X-Y$ dominates $e^{-G}/Z$ pointwise almost everywhere.

Triangulate each remaining cell using its generators. If a simplicial cone uses $l$ diagonal generators, $i$ first-copy and $j$ second-copy generators, then $i,j,l\le N$, $i+j+l=2N$, and its mass is a constant independent of $a$ times
$$
 (ab)^{l-N}a^i b^j=a^{N-j}b^{N-i}.
$$
Multiply by $(a+b)^{N-l}$ to raise the degree to $N$. Thus $1-\delta$ has nonnegative coefficients at that degree, proving (5).

## 3. Two estimates which suffice

We will prove
$$
 \begin{split}
 \sum_T\mu_T|\theta-s|&\le O_{r,\eta}(1)\min(d,1),\tag{7}\\
 1-\delta&\ge c_{r,\eta}\min(d,1)\qquad(N\text{ sufficiently large}).\tag{8}
 \end{split}
$$
To see their role, put $e=\min(d,1)$ and $\zeta_s=\nu_s-C_s a^s b^{N-s}$. By (2), (5), $0\le\zeta_s\le O_r(1)e\nu_s$. Its total by (8) is at least $c_{r,\eta}e$. Since $\max_s\nu_s=O_\eta(N^{-1/2})$ by Stirling, for a sufficiently small fixed $\tau>0$ and all sufficiently large $N$, at most half this guaranteed mass can lie at $|s-Na|\le\tau\sqrt N$. Therefore
$$
 \sum_s\zeta_s|s-Na|\ge c'_{r,\eta}e\sqrt N .
$$
This dominates (7) with a margin of the same order. By (4) and $\sum_s\nu_s|s-Na|\le\sqrt{Nab}$ this proves (1), since $1-1/Z=O_r(e)$. Crucially the error in (7) is of order $d$ even if $d$ tends to zero arbitrarily fast.

For (7), $|\theta-s|\le r$ because at most $r$ axes were omitted in favor of extras. Assume $0<d\le1$. For basis $T$ write $I$ for the omitted axes and $J$ for the extras used. Expand $|\det T|=|\det Q_{I,J}|$ by the triangle inequality over bijections matching $j\in J$ to rows $i_j\in I$. In each term bound the discrepancy by $\sum_{j\in J}|\beta(e_{i_j})-\beta(q_j)|$. A marked factor is bounded by
$$
 |q_{i_j j}|\,|\beta(e_{i_j})-\beta(q_j)|
 \le q^-_{i_j j}+\min(q^+_{i_j j},d).
$$
Indeed $\beta(q_j)\in\{0,1\}$ implies $\sum_i q^+_{ij}|\beta(e_i)-\beta(q_j)|\le d$ by using $\beta$ or $z-\beta$.

For the sum over prescriptions with weights $a^s b^{N-s}$, first condition on binary values on the extra columns of $T$. On axes outside $I$ the prescriptions are independent Bernoulli variables of parameter $a$. Each mismatch with the marked binary value has probability at least $\eta$. Let $H_j=\sum_i\min(q^+_{ij}/d,1)$. By the last necessary condition, the weighted mismatch sum with those truncated weights is at most one. Its probability is at most $C_r\exp(-c_\eta H_j)$, by applying Markov to the negative exponential, using $1-e^{-x}\ge(1-e^{-1})x$ for $0\le x\le1$ and discarding the at most $r$ omitted rows. Now sum even over all choices of matched rows without distinctness. The unmarked factors each cost at most $\|q_l\|_1\le3$, while the marked factor costs at most
$C_r d(1+H_j)\exp(-c_\eta H_j)$. There are boundedly many choices of $J$ and the mark. This proves (7).

## 4. Near-full mass forces a bounded simplex distortion

Suppose on a sequence $N\to\infty$ that $\delta\to1$. First we show $Z=O_{r,\eta}(1)$ along the sequence.

Take a Gale matrix with $r$ rows giving a basis of the kernel relations of $V$, and write $g_i\in\mathbb R^r$ for its $N+r$ columns. Thus $\sum_i g_i=0$. Change basis so that
$$
 \sum_i\|g_i\|_1\le r,\qquad \sum_{|J|=r}|\det g_J|\ge 1/r!.
$$
Indeed take $r$ vectors in $\sum_i[-g_i,g_i]$ of maximum absolute determinant and send them to the standard basis. The transformed zonotope lies in the unit cube by the replacement determinant bound, giving the first inequality. For the second, expand the determinant of those $r$ vectors and apply the triangle inequality over ordered tuples.

Write $D_J=|\det g_J|$. Complementary minors give $D_J=\lambda |\det V_{J^c}|$ with a common positive $\lambda$, as is also seen from the unnormalized Gale matrix $[-Q^\top\mid I]$. Thus $\max D_J=\lambda$. For a generic direction $t\in\mathbb R^r$ one has
$$
 \sum_{J:\ t\in\operatorname{cone}(g_J)}D_J=\lambda Z=:Z_G. \tag{9}
$$
Indeed minimize a linear cost on the nonnegative representations $Vx=w$, with cost vector $c$ satisfying $\sum c_i g_i=t$. At a basic solution on $J^c$, the reduced costs on $J$ are the coefficients representing $t$ in $g_J$ (subtract a row-space vector matching $c$ on $J^c$). Thus exactly the indicated cones on columns $V_{J^c}$ give the minimizing tiling, with strict reduced costs and uniqueness off walls. Integrating $e^{-zw}$ gives (9).

We have $Z_G\ge c_r>0$. The sum of the products $\prod_{i\in J}\|g_i\|_1$ is bounded in terms of $r$, so at least a fixed positive determinant sum comes from tuples whose normalized columns have determinant bounded below in absolute value. Each corresponding cone has spherical probability at least $c'_r$ by compactness and invertibility (equivalently each contains a fixed-size cap). Average (9) in $t$.

For a nonconstant full label with omitted indices $J$, the binary values on $J^c$ obey
$$
 -\sum_{i\notin J}g_i \xi_i\in\sum_{j\in J}[0,g_j].
 \tag{10}
$$
This follows by applying the Gale relations to the label. Its rank weights can again be summed by taking the $\xi_i$ independent Bernoulli$(a)$. We claim the total full-label mass using any omitted index with $\|g_j\|_1\le\epsilon$ is at most $C_{r,\eta}\sqrt\epsilon$.

To see this, hold $L=J\setminus\{j\}$ fixed, take a unit vector perpendicular to $g_L$ and let $t_i$ be the projections of $g_i$ onto it. Then $D_J$ is the $(r-1)$-volume of $g_L$ times $|t_j|$. Condition (10) requires zero in the interval with endpoints $\sum_{i\notin L\cup\{j\}} t_i\xi_i$ and that sum plus $t_j$. For either of the threshold indicators of $\sum_{i\notin L}t_i\xi_i>0$ and $\ge0$, the probability $p_j$ of changing the value by toggling coordinate $j$ has
$$
 \sum_{j\notin L}p_j^2\le 1/(ab).
$$
Indeed the inner product of that indicator with $(\xi_j-a)/\sqrt{ab}$ is $\pm\sqrt{ab}\,p_j$ by monotonicity in the coordinate, and those centered variables are orthonormal. The two indicators together cover ties when $t_j\ne0$; zero projections carry zero weight. By Cauchy–Schwarz the sum of $|t_j|$ times the interval probabilities for tiny columns is $O_{r,\eta}(\sqrt\epsilon)$, since $\sum_{\mathrm{tiny}} t_j^2\le r\epsilon$. Sum the $(r-1)$-volumes over $L$, bounded in terms of $r$, and divide by $Z_G$ in (3). This proves the claim.

Choose $\epsilon$ fixed small. There are at most $r/\epsilon$ nontiny columns. The constant pieces have mass $a^N+b^N=o(1)$. Consequently some $J$ has $D_J\gtrsim_{r,\eta} Z_G$, proving $Z=Z_G/\lambda=O_{r,\eta}(1)$.

## 5. A rigidity argument away from zero defect

We now show that $\delta\to1$ as $N\to\infty$ implies $d\to0$. Suppose instead $d\ge\epsilon_0>0$ on a subsequence. By §4 and (2), $d$ and all column $\ell_1$ norms are bounded. All distances of coefficient or ambient vectors below are in the $\ell_1$ norm unless otherwise indicated.

### 5.1. A translation test

Let $q$ have the independent remainder law in (6), with $\eta\le a,b$. For fixed $C,\epsilon>0$, if $|z\Delta|\le C$ and $\operatorname{dist}(\Delta,D)\ge\epsilon$, then
$$
 \Pr(q+\Delta\notin D)\ge c(C,\epsilon,r,\eta,\sup Z)>0.
 \tag{11}
$$
It suffices to condition $q$ on the standard orthant, of probability $1/Z$, where its coordinates are independent exponentials of mean $ab$. Membership requires $q\ge Qt-\Delta$ coordinatewise for some $t\ge0$. Write $R=1+\|\Delta\|_1$. For all $t\ge0$,
$$
 \|(Qt-\Delta)_+\|_1\ge c_0(R+\|t\|_1).
$$
In fact the left side is at least $\epsilon$ by distance to $D$, at least $\|t\|_1-C$ by the coordinate sum, and at least $(\|\Delta\|_1-C)/2-C'\|t\|_1$ by the bound on the column norms. These imply the claim.

Normalize the constraints by $R+\|t\|_1$. The vector on the right becomes $Qw-s\Delta/R$ with $w=t/(R+\|t\|_1)$, $s=R/(R+\|t\|_1)$, ranging over the fixed simplex $w,s\ge0,\sum w_j+s=1$ up to closure. Its positive part has sum $\ge c_0$, also on the closure. Cover this simplex by boundedly many fixed small neighborhoods. In each take coordinatewise lower bounds using its center vector minus $\kappa(\sum_j |q_j|+|\Delta|/R)$, with absolute values here taken componentwise, and radius $\kappa$ in the maximum norm. For small fixed $\kappa$ each lower bound still has positive part sum at least $c_0/2$. If any normalized constraints hold, the nonnegative $q$ must dominate one of these lower bounds since $R+\|t\|_1\ge1$. Failure for each lower bound has probability at least $1-\exp[-c_0/(2ab)]$. These failures are all coordinatewise decreasing, hence positively correlated by the product-measure association inequality (iterate the one-variable monotone covariance inequality). This proves (11).

Take $w$ from the normalized full law in §2. For any specified ray $v$ of $V$, allowed to vary deterministically with $N$, we have
$$
 \begin{split}
 \operatorname{dist}(U(w)+v-U(w+v),D)&\longrightarrow0,\\
 \operatorname{dist}(U(w)-U(w-v),D)&\longrightarrow0
 \end{split} \tag{12}
$$
in probability. Indeed shifting $X$ by $v$ multiplies the original joint density by at most $e^{1/a}$ in the likelihood-ratio sense (the shifted law is supported on a subset). So the failure probability of the shifted full event is $o(1)$ even conditioned on the original full event; likewise for shifting $Y$. By (6) the shifted remainders are $q$ plus the respective vectors in (12). Their added vectors have height in $[0,1]$: $zU(w)$ is the minimum of $zu$ over $u-v'=w$ with both inputs in $D$, so adding a height-one ray increases the minimum by between zero and one. Apply (11) and independence.

### 5.2. Approximate complementary projections

For any small fixed $\kappa>0$ call a nonconstant full basis good if $|\det T|\ge\kappa$. The normalized full probability of the other pieces is $o(1)+o_{\kappa\downarrow0}(1)$, in the sense that its $\limsup_{N\to\infty}$ tends to zero. Indeed §4 gives $\lambda\gtrsim1$ and uniformly little mass on bases omitting tiny Gale columns. Outside these, only boundedly many choices of omitted set remain, and each one's total over prescriptions is at most $|\det T|/Z$ before normalization.

On good bases $\|T^{-1}\|_{1\to1}\le C_\kappa$: permute columns and rows to put the retained axes first, leaving an identity block and an invertible block of size at most $r$ with determinant $\ge\kappa$ in absolute value. The other columns have bounded norms. Also any omitted axis has some $|q_{ij}|\ge c_\kappa$, by expansion of this block along the corresponding row. Thus all axes potentially omitted on good bases belong to a deterministic set of bounded size.

By (3), conditional on a good basis with its signs, $w+v$ stays in that piece with probability at least $\exp(-\|T^{-1}v\|_1/\eta)$, and likewise $w-v$. On these respective subevents (12) tests $(I-P_T)v$ and $P_Tv$. The lower probabilities are uniform at fixed $\kappa$. We can test all extras and all potentially omitted axes at once by the union bound on the exceptional **bases**: for each tested ray the probability of bases failing at a fixed tolerance is bounded by the corresponding failure probability in (12) divided by that lower probability. Retained axes have the conclusion automatically. Therefore with full-law probability tending to one,
$$
 \max_{v\text{ a ray of }V}
 [\operatorname{dist}(P_Tv,D)+\operatorname{dist}((I-P_T)v,D)]=o(1).
 \tag{13}
$$
Here and below this means convergence in probability, using fixed $\kappa$ first and then letting it decrease. Constant labels of vanishing probability can be discarded.

### 5.3. Robust vertices

After passing to subsequences and deleting at most $r$ rays, obtain lists $\mathcal R$ of rays such that:

* every original ray is at distance $o(1)$ from $\operatorname{conv}\mathcal R$, uniformly;
* every retained ray has distance at least some fixed $\epsilon_1>0$ from the convex hull of the other retained rays.

Indeed if the second assertion fails along a subsequence, remove a closest offending ray, keeping the first assertion by convexity. The process cannot go below $N$ rays since the axes can then be approximated by columns of a square matrix with $\ell_1$ operator distance $o(1)$ to the identity, which is invertible.

In fact $|\mathcal R|>N$ eventually. Otherwise approximate each axis by a convex combination of the $N$ rays, using itself when retained. The resulting matrix $A=R_0 B_0$ has determinant $1+o(1)$ since all but at most $r$ columns are unchanged and its remaining columns approximate the missing axes. Here $R_0$ is the matrix of retained rays and $B_0$ is column stochastic. Since $|\det R_0|\le1$, Hadamard's inequality forces every column of $B_0$ to have Euclidean norm $1-o(1)$, uniformly. Each is therefore $o(1)$ in $\ell_1$ from a unit coordinate vector, and those vectors are distinct (two columns close to the same coordinate would give determinant $o(1)$ by subtraction). Thus the retained rays are uniformly near axes by bounded column norms, all original extras are $o(1)$ from $S$, and $d\to0$, a contradiction.

By (13), uniformly on $\mathcal R$ in probability,
$$
 P_T v=\chi_v v+o(1),\qquad \chi_v\in\{0,1\}. \tag{14}
$$
Indeed the two parts of $v$ are close to cone points with nonnegative heights summing to $1+o(1)$. Write these points as nonnegative combinations of $\mathcal R$ up to $o(1)$, by the first property and bounded heights, and normalize the total coefficients to one. By the second property the coefficient off $v$ in the combined representation is $o(1)$. The heights of each part need not a priori be near endpoints; to see this, note that $P_T$ is a projection of bounded norm on good bases. If $P_Tv=t v+o(1)$ then $t(1-t)v=o(1)$ there by idempotence. Since $\|v\|_1\ge1$ this proves (14), first at fixed $\kappa$, then in probability. We can use $\chi_v=\mathbf1_{\{\beta v>1/2\}}$ since $zP_T=\beta$.

### 5.4. Separation and contradiction

Distinct retained rays have pairwise $\ell_\infty$ distance bounded below by a positive constant. Otherwise select a pair $v,v'$ with $u=v-v'$ having $\|u\|_\infty\to0$, $\epsilon_1\le\|u\|_1\le C$ and $zu=0$. On each good basis $P_Tu$ differs by $o(1)$ in $\ell_1$ from the coordinatewise binary truncation of $u$ on the retained axes, taking zero on omitted axes. Indeed at most $r$ coordinates were omitted and $\|P_T\|$ is bounded there. Under the prescription weights the coordinate signs on the axes are dominated, before normalization and up to the factor $|\det T|/Z$, by independent Bernoulli$(a)$ bits. Thus the retained signed sum tends to zero in probability and both retained and discarded $\ell_1$ masses are bounded below in probability: their means differ from $0,a\|u\|_1,b\|u\|_1$, respectively, by $o(1)$, and variances are at most $\|u\|_\infty\|u\|_1$. To pass the estimates to actual pieces, sum over the boundedly many good **column sets** at fixed $\kappa$, not over individually conditioned prescriptions: for each set use the full independent bit law before imposing validity. Choose $\kappa$ so their total probability stays positive. This contradicts (14): distinct bits give a height near $\pm1$, while equal bits give one vanishing part. This proves the asserted uniform separation.

For any such pair $u=v-v'$, choose an axis $i$ with $|u_i|\ge c>0$. Integration by parts for the density proportional to $e^{-G}$ gives
$$
 \mathbb E[w_i h(w)u]=u_i.
$$
Here $h(w)$ is the differential on the piece containing $w$; polyhedral walls give no jump of the density and exponential decay permits truncation. The moments $\mathbb E w_i^2$ are uniformly bounded: the law is that of $X-Y$ conditional on the full event of probability tending to one. In a triangulation of $D$ each $X_i$ is conditionally a sum of at most $r+1$ independent exponentials of mean $a$ with coefficients of absolute value at most one, since only axis $i$ and the extras contribute. Likewise for $Y_i$. As $h(w)u=(\beta v-\beta v')/(ab)$, Cauchy–Schwarz and (14) give
$$
 \Pr(\chi_v\ne\chi_{v'})\ge c_1>0
$$
uniformly over all distinct retained pairs for all large indices.

Finally choose a nonzero linear relation $\sum_{v\in\mathcal R}\lambda_v v=0$ with $\sum|\lambda_v|=1$. Some extra $v_*$ has $|\lambda_{v_*}|\ge c_2>0$, because the $\ell_1$ mass on axes is at most the bounded column-norm constant times the mass on extras, and there are at most $r$ extras. Apply $m$ independent projections as in (14), at each step choosing $P_T$ or $I-P_T$ to retain the bit of $v_*$. Choose $m$ fixed large so $(1-c_1)^m<c_2/8$. The expected absolute coefficient mass of other rays surviving all $m$ bits is at most $(1-c_1)^m$. With probability at least $3/4$ that mass is below $c_2/2$. Choose $\kappa$ fixed small enough that all $m$ bases are good with probability at least $3/4$ for large $N$. On this intersection, outside a set of probability $o(1)$, the composed linear map acts up to $o(1)$ uniformly on the retained rays as multiplication by the product of their survival bits: iterate (14) using the fixed bound on the $m$ operator norms. Apply the composition to the relation and take height. The surviving coefficient of $v_*$ cannot be canceled, since all rays have height one and the errors sum in absolute value to $o(1)$. This contradiction establishes $d\to0$ whenever $\delta\to1$.

## 6. The linear deficit near zero

It remains to rule out a sequence $N\to\infty$, $0<d\to0$, $(1-\delta)/d\to0$. Pass to subsequences as necessary, in particular so $a$ converges within the stated compact interval. Use the nonnegative matrices
$$
 R=Q^+,\qquad L=Q^-/d,\qquad \rho_j=\sum_i L_{ij}=d_j/d\le1.
$$
Thus $\sum_i R_{ij}=1+d_j$; $L_{ij}R_{ij}=0$. In this section $X_i$ will denote **independent mean-one exponential scalars**, not the cone vector of §2.

### 6.1. A one-sided gain and a signed gain

For $x\ge0$ set
$$
 B_i(x)=\max_{t\ge0,\ Rt\le x} L_{i\cdot}t.
$$
The sign of the $i$th coordinate is independent of this capacity in the following sense: the maximum can restrict to columns with $L_{ij}>0$, on which $R_{ij}=0$, so the value does not depend on $x_i$. The region of $D$ with only the $i$th coordinate negative contains points with the other coordinates $x_l\ge0$ and $-d B_i(x)\le x_i'<0$: an optimizing $t$ gives $Qt$ below these coordinates. Integrate over these disjoint regions, using $e^{-x_i'}\ge1$. This gives
$$
 (Z-1)/d\ge\sum_i\mathbb E B_i(X),\qquad (Z-1)/d\ge1. \tag{15}
$$

Independently assign each index to $A$ with probability $a$ and put
$$
 W_i=\begin{cases}aX_i&i\in A,\\-bX_i&i\notin A.\end{cases}
 \qquad \psi(w)=\sum_i (w_i^+/a+w_i^-/b).
$$
The density of $W$ is $e^{-\psi}$. Allowing the additional rays gives the gauge by a signed decomposition,
$$
 T=\psi(W)-G(W)=\max_{t\in\mathbb R^r}
 [\psi(W)-\psi(W-Qt)-\psi(t)]\ge0,\qquad
 Z\delta=\mathbb E e^T. \tag{16}
$$
Indeed positive and negative coefficients on each generator can be canceled to reduce cost. The maximum is attained; take a measurable optimizer, for instance a basic solution of the corresponding linear program with ties resolved in fixed order. Write $H=\|t\|_1$ and
$$
 J=\sum_{i\in A}((Qt)_i-W_i)_+
 +\sum_{i\notin A}(W_i-(Qt)_i)_+ .
$$
Expanding on the two signs, including this overshoot penalty, gives exactly
$$
 ab T=\sum_{i\notin A}(dL-R)_{i\cdot}t^+
       +\sum_{i\in A}(dL-R)_{i\cdot}t^- -J. \tag{17}
$$
Here the second sum uses the same matrix as the first because signs of both the input and the coefficient are reversed. In particular $T\le dH/(ab)$ and
$$
 J+\sum_{i\notin A}(Rt^+)_i+\sum_{i\in A}(Rt^-)_i\le dH. \tag{18}
$$
Also, with $x_A$ meaning zero outside $A$,
$$
 \|(Rt^+-aX_A)_+\|_1+\|(Rt^- - b X_{A^c})_+\|_1\le 4dH. \tag{19}
$$
For instance on $A$ the first overshoot is at most $(Qt-W)_++Rt^-+dLt^+$ coordinatewise; use the analogous bound on $A^c$ and add (18).

There are uniform exponential tails $\Pr(H\ge h)\le C_{r,\eta}e^{-c_{r,\eta}h}$ for small enough $d$. Indeed then some $|t_j|\ge H/r\ge h/r$. For that column, outside rows of total $R_{ij}$-mass $O_r(d)$, the sign must match $t_j$ by (18), and $X_i\ge hR_{ij}/(2r)$ by (19): on mismatches of the latter bound the overshoot costs at least $|t_j|R_{ij}/2$. For either fixed choice of sign let $Y$ be the sum of $R_{ij}$ over successful rows meeting both tests. Independence gives at $\lambda=h/(4r)$
$$
 \log\mathbb E e^{\lambda Y}
 \le(1-\eta)\sum_i(e^{\lambda R_{ij}}-1)e^{-2\lambda R_{ij}}
 \le(1-\eta)\lambda(1+d_j).
$$
Markov at $1-O_r(d)$ and a union over $2r$ choices prove the tail bound. Consequently (16) becomes
$$
 Z\delta=1+\mathbb E T+O_{r,\eta}(d^2). \tag{20}
$$

### 6.2. Reduction to finitely supported columns

Permute rows in order of decreasing $\sum_j R_{ij}$, and extract limits $\pi_{ij}=\lim R_{ij}$ for every fixed $i,j$, extending by zeros. Each limiting column has sum at most 1. Call a column effective if its limit has sum 1 and finite support. Every other column satisfies
$$
 \mathbb E |t_j|\longrightarrow0. \tag{21}
$$
Indeed if $|t_j|\ge\epsilon$ and $H\le M$, the mass of the opposite sign in that column is $\le dM/\epsilon$ by (18). Infinitely many positive limit entries preclude this in probability, by testing arbitrarily many fixed entries and using sign probabilities at most $1-\eta$. If the limit loses mass, the tail after row $m$ has mass bounded below for all large $N$, and individual entries bounded by $2r/m$. The opposite-sign tail mass has mean bounded below and variance $O_r(1/m)$ for either sign. Let $m$ tend to infinity. These arguments and the exponential tails give (21).

Let $B$ be the fixed finite union of the effective supports, and $\Pi$ the matrix of those columns $\pi_j$ there. Restrict to effective columns in the following capacity, while retaining the original varying $L_{ij}$:
$$
 F_i(x)=\max_{u\ge0,\,\Pi u\le x}
              \sum_{j\ \mathrm{effective}} L_{ij}u_j,\qquad
 F(x)=\sum_i F_i(x)\qquad(x\in\mathbb R_+^B).
$$
If there are no effective columns these functions are zero. Write $l_i=\max_j L_{ij}$, so $\sum_i l_i\le r$. Each $F_i$ is nonnegative, homogeneous, increasing in each resource and superadditive. It is Lipschitz in $\ell_1$ with constant $C_\Pi l_i$: to accommodate a smaller resource in one row, reduce the allocation using that row until feasible, losing at most $l_i$ times the resource decrease divided by the smallest positive entry of $\Pi$. Apply row by row, using the componentwise minimum for two general inputs. If $i\in B$ the function ignores $x_i$ for large $N$, since $\pi_{ij}>0$ implies $L_{ij}=0$ eventually.

The capacities transfer with the following errors:
$$
 \begin{split}
 \sum_i\mathbb E B_i(X)&\ge\mathbb E F(X_B)-o(1),\tag{22}\\
 \sum_i\mathbb E\left(\sum_{j\ \mathrm{effective}}
       L_{ij}t_j^+/a-F_i(X_{A\cap B})\right)_+&=o(1),\tag{23}
 \end{split}
$$
where $X_B$ is restricted to $B$ and all inputs of $F_i$ are viewed on $B$ with missing entries zero. The analogous second bound holds with $t^-/b$ and $A^c$. To check (22), on $B$ the matrices converge and off $B$ the total effective column mass tends to zero. An allocation feasible for $\Pi$ has norm at most $\sum_{i\in B}X_i$. For fixed positive values on $B$, scaling all such allocations by a common factor $1-o(1)$ makes them feasible on those rows for $R$. Outside $B$ it suffices that $X_l\ge (\sum_{i\in B}X_i)\sum_{j\ \mathrm{effective}}R_{lj}$ simultaneously, which conditionally has probability tending to one by the exponential law. Use $F(X_B)\le r\sum_{i\in B}X_i$ and dominated convergence for the errors. For (23), the effective allocations $t^+/a$ violate the limiting constraints by at most $o(1)H$ in total positive part by (19), entrywise convergence on $B$, and $a\ge\eta$. Apply the Lipschitz bound at the enlarged resources and sum.

### 6.3. Equality would force a loss

Define the nonnegative spill
$$
 U=\frac{1}{ab d}
  \left(\sum_{i\notin A}(Rt^+)_i+\sum_{i\in A}(Rt^-)_i\right).
$$
Divide (17) by $ab d$, discard the nonpositive overshoot term, and apply (21), (23). Because $F_i$ ignores sign $i$, the indicators $i\notin A$ and $i\in A$ have expectations $b$ and $a$ independently of the respective $F_i$ values. Thus
$$
 \mathbb E(T/d)+\mathbb E U
 \le \mathbb E[F(X_{A\cap B})+F(X_{B\setminus A})]+o(1)
 \le \mathbb E F(X_B)+o(1)
 \le (Z-1)/d+o(1). \tag{24}
$$
The second inequality is superadditivity; the last uses (15), (22). By assumption $1-\delta=o(d)$, and $Z=1+O_r(d)$, so (20) forces equality up to $o(1)$ throughout (24). In particular $\mathbb E U=o(1)$, $\mathbb E F(X_B)\ge1-o(1)$, and
$$
 \mathbb E\sum_{i\notin A}
 \left(F_i(X_{A\cap B})-
     \sum_{j\ \mathrm{effective}}L_{ij}t_j^+/a\right)_+=o(1). \tag{25}
$$
Indeed these positive losses, with factor $1/b$, were omitted in the first inequality of (24); the opposite errors are $o(1)$ by (23).

By the uniform Lipschitz bound pass to a locally uniform limit $F_*$ on this fixed finite orthant. The expectation bounds pass by linear domination. The superadditivity gap has expectation zero in the limit. Every partition of $B$ has probability bounded below, and the exponential variables have full support. Consequently
$$
 F_*(x)=F_*(x_A)+F_*(x_{B\setminus A})
$$
for every $x\ge0$ and every subset $A$ of $B$. Hence $F_*$ is linear. There is a fixed $h\in B$ with $F(e_h)\ge c>0$ for large $N$. But
$$
 F_i(e_h)=m_i:=\max_{j:\pi_j=e_h} L_{ij},
$$
with an empty maximum interpreted as zero, since only singleton columns at $h$ can be used there. In particular $m_h=0$ and $\sum_i m_i\ge c$.

Consider assignments $A\cap B=\{h\}$, an event of probability bounded below. Conditional on this, with further probability bounded below by a positive constant, all of the following hold:
$$
 \sum_{i\notin A}m_i\ge(\eta/2)\sum_i m_i,\qquad
 \sum_{i\notin A}R_{ij}\ge(\eta/2)\sum_{i\ne h}R_{ij}
 \quad\text{for every }j\text{ with }\pi_j=e_h.
 \tag{26}
$$
Indeed the relevant nonnegative sums exclude $h$, other elements of $B$ are already in $A^c$, and each remaining row is in $A^c$ with probability $b\ge\eta$. For any such sum the expected fraction is at least $\eta$, so the probability of fraction at least $\eta/2$ is at least $\eta/2$ (a zero sum is automatic). These events are increasing in the independent indicators of $A^c$; apply product association and use at most $r+1$ conditions. Intersect also with $X_h\ge1$, independently.

On this event (25) requires a contribution bounded below in expectation from $\sum_{i\notin A}\sum_{j\ \mathrm{effective}} L_{ij}t_j^+/a$, since the corresponding capacity sum is $X_h\sum_{i\notin A}m_i$. But effective columns not supported just at $h$ have $t_j^+\le O_\Pi(dH)$ there by (18), because a positive limiting row lies in $B\setminus A$. For each singleton column at $h$, maximality gives $R_{hj}\le1$, so
$$
 \sum_{i\ne h}R_{ij}\ge d_j=d\rho_j .
$$
Now (26) bounds $\sum_{j:\pi_j=e_h}\rho_j t_j^+$ by $2ab U/\eta$ on the event. The expectation tends to zero, contradicting the required contribution. This completes the small-defect argument.

## 7. Quantifiers and limits

If (8) failed with the stated quantifiers, there would be a sequence $N\to\infty$, $d>0$, $a\in[\eta,1-\eta]$ with $(1-\delta)/\min(d,1)\to0$. By §§4–5 it must have $d\to0$, and §6 rules this out. This establishes (8) and proves (1) under genericity by §3, with constants uniform in the indicated parameters.

For a prescribed maximum vertex simplex $S$ take $N>r$ and first move the extras a fraction $\epsilon>0$ toward $p=\mathbf1/N$. This makes each nonbasis absolute maximal minor strictly less than 1: expand multilinearly in the moved extras. The unmoved term has absolute value at most one, terms with two copies of $p$ vanish, and a single copy gives absolute determinant strictly below one by averaging the axes, at least one of which was already retained. Extremality persists for small motions of the original vertices. Now impose genericity by an arbitrarily smaller perturbation preserving this maximum simplex. Let both perturbations tend to zero; volume and hull volume are continuous. Thus the same constants work without genericity.

Finally a maximum inscribed simplex not necessarily on vertices has its $N$ columns each given by convex combinations of vertices. Expand the signed determinant by independent choices from those combinations. Since it has maximum absolute value, every tuple of positive probability is itself a maximum vertex simplex with consistent sign. In particular its random centroid averages to the given centroid. Convexity in the center from (4) finishes (1) in full stated scope.
