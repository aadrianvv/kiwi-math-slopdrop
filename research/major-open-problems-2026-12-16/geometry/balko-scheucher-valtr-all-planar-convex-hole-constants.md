# Exact leading constants for every fixed planar convex-hole count

[Balko–Scheucher–Valtr, Theorems 6–7 and the open problems following them](https://arxiv.org/pdf/2111.12533#page=6) prove the planar limit exists and is independent of the sampling body. They give \(c_3=2\), \(c_4=10-2\pi^2/3\), ask for exact values at \(k>4\), and note that \(c_4=c_5\) might hold. Here all the constants are explicit; in fact \(c_5<c_4\). This is a fixed-\(k\) companion to the all-dimensional anchored limit proof, not another largest-hole result.

For \(n\) uniform independent points in any planar convex body \(K\) of positive area, write \(H_k(n)\) for the number of unordered convex \(k\)-holes, and \(c_k=\lim n^{-2}\mathbb E H_k(n)\). Then for every \(k\ge3\),
\[
 \boxed{\displaystyle c_k=[w^k]\frac{1+\cos\bigl(\pi\sqrt{1-8w}\bigr)}{16\pi^2}.}              \tag{1}
\]
The right side inside the coefficient operator is entire, with no square-root branch dependence. In particular
\[
 c_3=2,\qquad c_4=10-\frac{2\pi^2}{3},\qquad
 c_5=56-\frac{16\pi^2}{3},\qquad
 c_6=336-\frac{112\pi^2}{3}+\frac{16\pi^4}{45}.
\]
Thus \(c_5=3.3621098\ldots<c_4=3.4202637\ldots\), since \(c_5-c_4=46-(14/3)\pi^2<0\). The formula also gives, for every \(3\le k\le n\), \(\mathbb E H_k(n)\le n(n-1)c_k\), and
\[
 c_k=\frac{(8\pi^2)^k}{16\pi^2(2k)!}\bigl(1+O(k^{-1})\bigr).
 \tag{2}
\]

## 1. Two independent chains in the flattened coordinates

Use the planar case of [the companion's maximal-anchor formula (3)](balko-scheucher-valtr-fixed-random-convex-holes-limit-and-volume-law.md): the anchors of each candidate polygon are its unique diametral pair. In the limit, all other projected points lie on the segment between them, exactly the condition that they are the maximal projected pair. Write their projections in units of the anchor distance \(A\), thus putting the anchors at \((0,0)\), \((1,0)\). Measure scaled heights in units of \(|K|/A\). The Jacobian of each projection-height pair in the companion formula is then exactly \(|K|\); integrating the two anchors over \(K^2\) cancels the last factors of \(|K|\). Hence for \(m=k-2\),
\[
 c_{m+2}=\frac{1}{2m!}\int_{[0,1]^m}\int_{\mathbb R^m}
   \mathbf 1_{\rm vertices}\,
   e^{-|\operatorname{conv}((0,0),(1,0),(x_i,z_i)_{i\le m})|}\,dz\,dx.                  \tag{3}
\]
Alternatively this follows directly from flattening normal coordinates at each pair of labels, with Jacobian \(n^{-m}\), and dominated convergence from the triangle-area lower bound \(\max_i |z_i|/2\) in the scaled coordinates.

Except on null sets, points with positive heights must be vertices of the upper hull chain and points with negative heights vertices of the lower one, because the horizontal anchor segment is in the hull. The two chains have no coupled constraint. After reversing negative heights, each consists of a strictly concave piecewise-linear graph with the anchors as endpoints; the two areas add. Let \(J_p\) be the integral for a single positive chain of \(p\) labeled points, including its factor \(e^{-\mathrm{area}}\), and \(J_0=1\). Splitting by signs of the \(m\) heights gives the integral in (3) as \(\sum_{p+q=m}\binom mp J_pJ_q\).

For a chain, first order the interior projections \(0<x_1<\cdots<x_p<1\). Write \(h_i=x_i-x_{i-1}\), \(i=1,\ldots,p+1\), with \(x_0=0,x_{p+1}=1\). The positive slope drops \(\lambda_i\) at the interior vertices are coordinates for the strictly concave heights. A unit drop at \(x_i\) has height function \(G(x,x_i)=\min(x,x_i)(1-\max(x,x_i))\), the piecewise-linear tent of zero boundary values. The area is therefore \(\tfrac12\sum_i x_i(1-x_i)\lambda_i\). The Jacobian from drops to heights is \(\prod_i h_i\): the inverse map is tridiagonal with diagonal \(h_i^{-1}+h_{i+1}^{-1}\) and off-diagonal \(-h_{i+1}^{-1}\); its leading \(r\)-minor equals \((\sum_{j=1}^{r+1}h_j)/\prod_{j=1}^{r+1}h_j\) by determinant expansion. Integration over independent \(\lambda_i>0\), cancellation of the two end gaps, and restoring labels give
\[
 J_p=2^p p!\,A_p,\quad
 A_p=\int_{0<x_1<\cdots<x_p<1}\ \prod_{i=1}^{p-1}
            \frac{x_{i+1}-x_i}{x_{i+1}(1-x_i)}\,dx,\qquad A_0=1.
\]
Thus \(c_{m+2}=2^{m-1}\sum_{p+q=m}A_pA_q\).

## 2. A scalar generating function

Define \(u_1(y)=1\) and
\[
 u_{p+1}(y)=\int_0^y\frac{y-x}{y(1-x)}\,u_p(x)\,dx .
\]
Then \(A_p=\int_0^1u_p(y)\,dy\) for \(p\ge1\). The kernel belongs to \([0,1]\) on \(0<x<y<1\), so \(u_p(y)\le y^{p-1}/(p-1)!\). The entire generating series \(U(z,y)=\sum_{p\ge1}u_p(y)z^{p-1}\) converges uniformly in \(0\le y\le1\) on compact \(z\)-sets. Let \(v(y)=yU(z,y)\). The recurrence gives
\[
 v(y)=y+z\int_0^y (y-x)\frac{v(x)}{x(1-x)}\,dx,\qquad
 v(1)=1+z\int_0^1 U(z,y)\,dy.
\]
On \(0<y<1\), \(v''=zv/(y(1-y))\), with \(v(0)=0\), \(v'(0)=1\). For \(a+b=1,\ ab=z\), the solution divided by \(y\) is \({}_2F_1(a,b;2;y)\): substitution gives \(y(1-y)U''+2(1-y)U'-zU=0\). The analytic-at-zero hypergeometric solution makes \(v''\) bounded near zero and reconstructs the Volterra integral with the correct initial data; uniqueness there follows by iterating the kernel bounded by one. For small real \(z>0\), take \(a,b\in(0,1)\). Euler's beta integral at \(y=1\) and the gamma reflection identity yield
\[
 B(z):=\sum_{p\ge0}A_pz^p=v(1)
 =\frac{1}{\Gamma(2-a)\Gamma(2-b)}
 =\frac{\sin(\pi a)}{\pi z}
 =\frac{\cos((\pi/2)\sqrt{1-4z})}{\pi z}.
\]
The apparent singularity at zero is removable and the equality extends by analyticity. Now \(\sum_{m\ge0}c_{m+2}w^m=\tfrac12 B(2w)^2\) with the purely formal \(m=0\) coefficient \(1/2\); multiplying by \(w^2\) proves (1).

For (2), expand the cosine of the square root to obtain
\[
 c_k=\frac{8^k}{16\pi^2}
 \sum_{\ell=0}^\infty (-1)^\ell\binom{k+\ell}{k}\frac{\pi^{2k+2\ell}}{(2k+2\ell)!}.
\]
Ratios of absolute consecutive terms are \(\pi^2/[2(\ell+1)(2k+2\ell+1)]\). The first term therefore gives (2).

## 3. Finite-sample upper bound

Before taking \(n\to\infty\), choose the actual diametral anchor labels and apply the same flattened coordinates. The projected \(x_i\) still belong to \([0,1]\); drop the other restrictions that the sites lie in \(K\) and the chosen pair is maximal. The void factor on hulls of scaled area \(t\le n\) is now \((1-t/n)^{n-k}\), and put it zero at \(t>n\). At each horizontal configuration the allowed heights in (3) form a cone and the area is homogeneous of degree one, so replacing \(e^{-t}\) by this factor multiplies the integral by
\[
 \frac{\int_0^n t^{m-1}(1-t/n)^{n-k}\,dt}{\Gamma(m)}
 =n^m\frac{(n-k)!}{(n-2)!}.
\]
Together with the Jacobian \(n^{-m}\) and label choices \(\binom nk\binom{k}{2}\), this yields \(\mathbb E H_k(n)\le n(n-1)c_k\), including \(n=k\).
