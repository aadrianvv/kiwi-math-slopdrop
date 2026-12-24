# Local supermultiplicativity of cube sections under tensor products

## 1. Statement and bridge to sharp symmetric slicing

For centrally symmetric bodies $K=-K\subset\mathbb R^n$, $L=-L\subset\mathbb R^m$ of positive volume, set $Q_d=[-1,1]^d$ and
$$
 T(K,L)=\{X\in\mathbb R^{m\times n}: X^\top u\in K\text{ for every }u\in L^\circ\},\qquad
 R(K,L)=\frac{2^{mn}|T(K,L)|}{|K|^m |L|^n}.
$$
The condition is $|u^\top Xv|\le1$ for every $u\in L^\circ,v\in K^\circ$; this is the [injective tensor product body](https://arxiv.org/abs/1906.11377). Thus $R$ is symmetric in the two factors, invariant under separate invertible linear changes, and equal to one if either factor is a parallelotope. It is also multiplicative under Cartesian products in either variable. If $K,L$ are sections by subspaces $E,F$ of cubes of side 1, the tensor product of those two subspaces cuts its side-1 cube in precisely $2T(K,L)$ in orthonormal coordinates. Indeed the coordinate functionals on each subspace, multiplied by 2, generate the polar by signed convex hull, and their products, multiplied by 2 instead of 4, cut out the side-1 tensor section. Thus the volume of that section divided by $|K|^m|L|^n$ equals $R$. 

The prospective global inequality is $R(K,L)\ge1$. This would imply the sharp cube conjecture for symmetric slicing. Indeed let $L_m=\{z\in Q_m: |\sum z_i|\le1\}$. Then
$$
 R(K,L_m)=
 \frac{\Pr(\sum_{j=1}^m X_j\in K)}{\Pr(|\sum_{j=1}^m U_j|\le1)^n},
$$
where $X_j$ are iid uniform on $K$, $U_j$ iid uniform on $[-1,1]$. The local central limit theorem gives
$$
 \lim_{m\to\infty} R(K,L_m)=
        \frac{|K|}{12^{n/2}\sqrt{\det\operatorname{Cov}K}} .
$$
For completeness the characteristic function of the uniform law is square-integrable by Plancherel, strictly below 1 in modulus away from zero and tends to zero at infinity. In Fourier inversion for the normalized sum its $m$-th power outside any fixed neighborhood of zero in the unscaled variable therefore contributes $O(m^{n/2}c^{m-2})$, $c<1$. Inside a sufficiently small neighborhood the scaled integrand is dominated by an integrable Gaussian, and the quadratic expansion gives convergence to the limiting Gaussian density uniformly. Integrate over $m^{-1/2}K$ and similarly over $m^{-1/2}[-1,1]$ to get the formula.

**Local theorem.** Fix $m,n\ge2$ and $\varepsilon>0$. There exist $\delta,c>0$ depending only on those data with the following property. If $L$ has Banach–Mazur distance $\ge1+\varepsilon$ from $Q_m$ and $K$ has distance $\le1+\delta$ from $Q_n$, then
$$
                       R(K,L)\ge 1+c\,d(K),\qquad
 d(K)=1-\frac{|K|}{\min\{|P|:P\text{ a centered parallelotope containing }K\}} .
$$
Thus the local minimum is strict modulo linear maps, uniform for $L$ in any fixed-dimensional closed family excluding parallelotopes. The constants are **not uniform in $m$**; the theorem does not prove global slicing. When $L$ is a parallelotope equality holds identically. The simultaneous approach of both factors to parallelotopes is not covered.

## 2. Cube normalization and scalar contraction

Normalize $K$ by its minimum-volume containing parallelotope: choose rows $v_i$ in $K^\circ$ maximizing the absolute determinant and use them as coordinate functionals. In these coordinates $K\subset Q_n$ and $\pm e_i\in K$, since replacing any one maximizing row shows all coordinates of every new polar point have magnitude at most one. For a sequence $K\to Q_n$ in Banach–Mazur distance this normalization gives Hausdorff convergence to $Q_n$. Indeed first sandwich $K$ between homothetic cubes of radii tending to one. Any limiting maximizing tuple is maximizing in $Q_n^\circ=B_1^n$, hence is a signed coordinate basis by the Euclidean Hadamard bound and its equality cases.

Write $\rho_K$ for the gauge. On the facet with coordinate $i$ fixed to 1 set $g_i(s)=\rho_K(1,s)-1$ in the other $d=n-1$ coordinates, using the corresponding ordering. These functions are convex, nonnegative, vanish at zero and bounded by $\tau=\max_{Q_n}\rho_K-1\to0$. With $U$ uniform on $Q_d$ put $e_i' = E g_i(U)$, $e=\sum_i e_i'$. Cone integration in $Q_n$ gives
$$
 d(K)=\frac1n\sum_i E[1-(1+g_i(U))^{-n}]
                  =(1+O_n(\tau))\,e.                                    \tag{1}
$$

For a fixed $L$ let $Y$ have cone probability on $\partial L$, i.e. the radial boundary point obtained from its uniform volume. Almost surely there is a unique $u_0\in L^\circ$ with $u_0\cdot Y=1$ by almost-everywhere differentiability of the gauge. If $Z_j$ are $d$ independent uniform points of $L$, independent of $Y$, then for nonnegative convex $g$ on $Q_d$ vanishing at zero,
$$
 E_{Y,Z}g((u_0\cdot Z_j)_j)\le (1-\kappa_L) E_U g(U)                         \tag{2}
$$
for some $\kappa_L>0$ unless $L$ is a parallelotope. In fact for each fixed $u_0$ the marginal is even unimodal on $[-1,1]$ by Brunn–Minkowski, thus a mixture $A U_1$ of centered uniform laws by layer cake, with $0\le A\le1$. For independent copies $A_j$ replace them all by $a=\max_j A_j$: the expectation conditionally increases, since centered uniform averages of a convex function increase with the radius in each coordinate. Then $g(aU)\le a g(U)$. One can take $\kappa_L=E(1-\max_j A_j)$, zero only if the scalar marginal is uniform for cone-almost every $Y$.

A uniform scalar marginal means $L$ is a prism in that direction, possibly sheared. Indeed the parallel sections have constant positive $(m-1)$-volume, up to and including the endpoints by Hausdorff continuity of sections from inside the interval (compactness and convex interpolation toward an interior section). Equality in Brunn–Minkowski for opposite end sections makes them translates. Their convex hull already has the full volume, hence equals $L$. In particular $L=B+[-v,v]$ with $B\subset\ker u_0$ and $u_0\cdot v=1$. If almost every normal has this property, select $m$ linearly independent such normals. These exist since regular normals with full cone measure span: otherwise a common nonzero vector would annihilate the gradient of the gauge a.e., impossible by absolute continuity on almost every parallel line and boundedness of $L$. For two nonparallel prism normals $u_i,u_j$ one has $u_j\cdot v_i=0$: otherwise the $u_j$-face of the prism in direction $v_i$ lies in one $u_i$-end facet, contrary to its dimension $m-1$. Thus the $v_i$ form the dual basis, and the interval in each basis direction is the whole coordinate interval $[-1,1]$ with the other coordinates fixed at any admissible values. Starting at the origin and changing coordinates successively gives a parallelotope.

## 3. Uniform control of convex spikes

We record a useful technical estimate where the functions may vary. Let $r_j$ be independent variables on $[0,1]$ of density $m r^{m-1}$. Fix $a\in[-1,1]^d$. For any sequence $g$ of continuous convex nonnegative functions on $Q_d$, normalized by $E_U g=1$,
$$
 E_r\sup_{\substack{|b_j-a_j|\le t\\ |b_j|\le1}} g((r_j b_j)_j)
   \le E_r g((r_j a_j)_j)+o_{a,m,d}(1),\qquad t\downarrow0.           \tag{3}
$$
The left side is bounded by an absolute constant depending only on $m,d$, even for unrestricted $b$.

Here are details. In one variable let $h\ge0$ be convex. On any fixed compact interior interval its supremum and Lipschitz norm are bounded by $C\int_{-1}^1 h$, by averaging on a slightly larger centered interval about each point and using the convex secant bounds. For every $|b|\le1$ the expectation $E h(rb)$ is at most $C_m\int h$: for $|b|\ge1/2$ use the bounded density and otherwise the interior bound. For fixed $|a|<1$ and small $t$, the positive part of $h(rb)-h(ra)$ is bounded by $C_a t\int h$. For $a=1$, the shift is inward and on $[0,1]$ a lower bound for all slopes follows from the interior bound at zero; this gives the same positive-part estimate. Reflect for $a=-1$. In several variables the supremum is achieved at one of at most $2^d$ endpoint choices $b$ independent of $r$. For each such choice telescope the difference from $a$ one coordinate at a time, keeping only positive parts. Use the one-variable estimate and integrate the remaining coordinates with the uniform $E h(rb)$ bound applied successively, noting that integrals of convex nonnegative functions remain convex and nonnegative. This proves (3). For the unrestricted supremum use the $2^d$ corners directly.

We also need a varying-body consequence. Suppose $L_k\to L$ in Hausdorff distance, uniformly bounded with a common inner ball, and $\eta_k\downarrow0$. Draw $Y_k$ with cone probability on $\partial L_k$ and $Z_{k,j}$ iid uniform in $L_k$, independently. Put
$$
 S_k(Y_k)=\{u\in L_k^\circ:u\cdot Y_k\ge 1-\eta_k\}.
$$
Then for varying $g=g_k$ as above with $g(0)=0$,
$$
 E\sup_{u\in S_k(Y_k)} g((u\cdot Z_{k,j})_j)
                      \le 1-\kappa_L+o(1).                            \tag{4}
$$
To see this use fixed spherical directions for $Y_k$ and the radial endpoints of $Z_{k,j}$. Their densities relative to uniform directions are proportional to the $m$-th power of the radial function, so converge uniformly to the corresponding limiting densities. The radial fractions of the $Z_{k,j}$ are precisely the independent variables in (3). For almost every tuple of directions, compactness and uniqueness of the limiting supporting normal imply that all possible coefficients $u\cdot(Z_{k,j}/r_j)$ with $u\in S_k$ converge uniformly to $a_j=u_0\cdot (Z_j/r_j)$ in the limiting body. Now use (3), its uniform bound and dominated convergence on the excess; then (2) in the limit body with the very same varying functions. This proves (4), including when the limiting scalar coefficients can be $\pm1$ on a positive set of directions.

## 4. Maximum column and the exceptional event

We argue on arbitrary sequences of normalized $K_k\to Q_n$ with $e>0$ and $L_k\to L$ as above, suppressing the subscript $k$. Here $\kappa_L$ in the following estimates always refers to the limiting body. Draw the $n$ columns of $X$ independently and uniformly in the current $L$. Since $K\subset Q_n$, $T(K,L)\subset L^n$, and we must bound $\Pr(X\notin T)$. Let $R_*$ be the largest column gauge and $I$ its unique maximizing index. Then $I$ is uniform, $R_*$ independent of $I$ with distribution function $r^{mn}$ for $0\le r\le1$, and conditional on $I$ the normalized matrix $X/R_*$ has column $I$ distributed as $Y$ on the boundary and the others $Z_j$ iid uniform in $L$, all independent of $R_*$. This follows immediately by conditioning on the largest of the independent gauge radii. For $b\ge0$ an upper bound $1+b$ on the corresponding maximum $\rho_K((X/R_*)^\top u)$ contributes at most $mn b$ to the conditional failure probability.

Take $\eta=\sqrt{\tau}$ for $\tau>0$ small. If $|u\cdot Y|\ge1-\eta$, change the sign of $u$ if needed. By convex interpolation between the two opposite $I$-facets,
$$
 \rho_K((X/R_*)^\top u)
 \le1+g_I(s)+(\eta/2) g_I(-s),\qquad s=(u\cdot Z_j)_{j\ne I}.
$$
Estimate (4) and symmetry bound the mean excess of the supremum over this part by $(1-\kappa_L+o(1))e_I'$ (zero if $g_I$ is zero).

If $|u\cdot Y|<1-\eta$ but the gauge exceeds one, some other coordinate $j\ne I$ satisfies $|u\cdot Z_j|>(1+\tau)^{-1}$ since $\rho_K\le(1+\tau)\|\cdot\|_\infty$. In particular the radius $r_j$ exceeds $(1+\tau)^{-1}$, an event of probability $O_m(\tau)$. Interpolate now between the two $j$-facets; the excess is at most
$$
 \sup\{g_j(s): |s_I|\le1-\eta,\ |s_\ell|\le r_\ell\ \ (\ell\ne I,j)\}.
$$
This is independent of $r_j$. Its expectation is at most $C_{m,n} e_j'/\eta$: average in the $I$-variable over a centered interval of radius $\eta$ about the point tested, using convexity, then bound the remaining supremum by the unrestricted-corner estimate of §3. Summing over $j\ne I$ gives $O_{m,n}(\tau/\eta)e=o(e)$.

Finally integrate and average over $I$. We have shown
$$
 \Pr(X\notin T)\le m(1-\kappa_L+o(1))e,\qquad
 R(K,L_{\rm current})=\Pr(X\in T)/(1-d(K))^m
                     \ge1+(m\kappa_L+o(1))d(K).
$$
For the stated uniform conclusion argue by contradiction: otherwise take distances tending to one for $K$ and gap ratios tending to zero or negative, normalize $L$ by John's ellipsoid and pass to a Hausdorff convergent subsequence. Banach–Mazur separation ensures the limiting $L$ is not a parallelotope, giving the contradiction. This completes the proof.

