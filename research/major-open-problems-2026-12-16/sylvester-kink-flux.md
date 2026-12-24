# A crossing-edge flux formula for planar convex-position probability

This is a variational identity, **not** a proof of the triangle minimum. It bypasses the endpoint-polynomial comparison but leaves an averaged sign question.

Let $K$ be a planar convex body of area $A>0$ and let $f$ be continuous on its $x$-projection. Put $K_t=\{(x,y+t f(x)):(x,y)\in K\}$; assume these are convex for $t$ in an open interval. Write $p_n(t)$ for the probability that all $n$ iid uniform points of $K_t$ are vertices of their convex hull. The map transporting the sample from $K$ to $K_t$ preserves area.

For an edge $e$ with endpoints having abscissae $a<c$, put $L=c-a$, $D_e(x)=[f(a),f(c)] (x)-f(x)$ for $a<x<c$, where brackets denote linear interpolation. Define $w_e=2\int_a^c D_e(x)\,dx$. Give a lower convex hull edge sign $\sigma_e=+1$ and an upper edge sign $-1$. On a convex-position sample let $H=\sum_e\sigma_e w_e$. On a two-point sample take both oriented copies, so $H=0$.

Write $\mathbb E_{k,t}^\star Z=\mathbb E[\mathbf 1_{\rm all\ convex} Z]$ on $k$ points sampled from $K_t$ (not divided by the probability of convex position). For all $n\ge4$,
\[
 p_n'(t)=\frac{n}{2A}\,\mathbb E_{n-1,t}^\star H,\qquad
 p_n''(t)=\frac{n(n-1)}{4A^2}\,
  \mathbb E_{n-2,t}^\star\left(H^2-2\sum_e L\int_a^c D_e(x)^2\,dx\right).          \tag{1}
\]

**Proof.** For a fixed collection of distinct abscissae every oriented triple determinant is affine in $t$. Outside collinearity walls the convex-position indicator and, where relevant, the weighted value $H$ are constant. On the wall for a triple with ordered abscissae $a<x<c$, write $z$ for the middle point's height minus the interpolation of the outer two. Its velocity is $-D_e(x)$. Away from other collinearities, deleting the middle point must leave all points in convex position and the outer pair must be an edge $e$, in order for one side of the wall to be an all-convex sample. Indeed at the wall the middle point is strictly between the two outer ones; if the segment lies in the interior the middle point remains interior locally, and any nonextreme other point of the reduced configuration stays nonextreme. When $e$ is a lower edge the admissible side is $z<0$; when upper it is $z>0$. Thus the signed flux, with the height integration performed, is $\sigma_e D_e(x)$ times the value on the convex side. For the unweighted indicator this value is one.

Here are analytic details for applying this wall computation. At each fixed $t$, an increment $\eta$ can only change a given triple sign when $|z|\le2|\eta|\|f\|_\infty$. At fixed distinct abscissae the height coordinates have a bounded constant density on a box. Two distinct walls have linearly independent normals (their three-element supports differ); simultaneous crossings have volume $O_x(\eta^2)$. Integrating across one wall at fixed outer heights gives the stated signed flux by the one-dimensional interval length, because ties with further walls or with the middle chord boundary occur on a null set there. In fact the interpolation point is interior to $K_t$ whenever the other two points are interior, by convexity. For domination after dividing by $|\eta|$, integrate with the **unnormalized** box density first: each one-wall strip has volume bounded by $4|\eta|\|f\|_\infty$ times the product of the other chord widths, uniformly bounded over abscissae. All weights are uniformly bounded. This proves differentiation under the integrals and does not require a uniform estimate on inverse gaps.

Sum over the index of the middle point and the unordered pair of outer indices. The remaining sample is iid; on convex-position samples each eligible unordered pair is precisely one edge. The omitted middle point contributes the factor $dx/A$. This proves the first formula.

For the weighted indicator with $n-1$ points the same calculation applies. After inserting the moving point into an edge, its value on the admissible side is
\[
                        H_{\rm new}=H-\sigma_e L D_e(x),
\]
since $w_e$ minus the sum of the two new weights is $L D_e(x)$ by triangular integration. When $n=4$ the reduced sample has two points; both sides then contribute, with their respective weighted values, exactly as if both signed copies of $e$ were used. Thus the integral of the weighted signed flux is
\[
 \sum_e\int_a^c \sigma_e D_e(x)(H-\sigma_e L D_e(x))\,dx
 =\tfrac12 H^2-\sum_e L\int_a^c D_e(x)^2\,dx.
\]
Multiplying by $(n-1)/A$ and the first prefactor proves (1).

## A single admissible hinge

Take $f(x)=x_+$. Only edges crossing the line $x=0$ contribute. For endpoints $a<0<c$ one has $w_e=(-a)c$ and $L\int D_e^2=w_e^2/3$, since $D_e$ is triangular of height $w_e/L$. Denote the two crossing weights by $w_l,w_u$, both zero if the hull does not straddle the line. Then
\[
 p_n''(t)=\frac{n(n-1)}{4A^2}\,
  \mathbb E_{n-2,t}^\star
       \left[\frac{w_l^2+w_u^2}{3}-2w_l w_u\right].                  \tag{2}
\]
If a polygon is a local minimizer, every internal diagonal may be taken as this vertical axis. Each endpoint of that diagonal contributes a strict corner to the appropriate vertical chord boundary; the small simultaneous slope change therefore preserves convexity for both signs of $t$. It follows that for each diagonal
\[
 \mathbb E_{n-1,0}^\star(w_l-w_u)=0,\qquad
 \mathbb E_{n-2,0}^\star(w_l^2+w_u^2)\ \ge\ 6\mathbb E_{n-2,0}^\star w_lw_u.
\]
At $n=4$ the latter is impossible since both weights are identical and positive with positive probability. For larger $n$ arbitrary straddling samples can make the integrand in (2) positive or negative. No universal expected sign is claimed.
