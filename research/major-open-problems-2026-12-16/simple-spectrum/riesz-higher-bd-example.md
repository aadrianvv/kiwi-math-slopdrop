# A rank-(2,2) model-set obstruction with correct density and a bounded displacement on the primal side

This example illustrates [the higher-rank necessity theorem](riesz-higher-bd.md). It does not assert that the sampling domain has no exponential Riesz basis: it even admits an orthogonal exponential basis. The prescribed model-set spectrum is what fails.

Use $d=m=2$. Let
\[
 \alpha_1=\sum_{\substack{j\ge2\\ j\ {\rm even}}}3^{-j!},\qquad
 \alpha_2=\sum_{\substack{j\ge2\\ j\ {\rm odd}}}3^{-j!},\qquad
 A=[\,\alpha,\ c\,],\qquad c=(\sqrt2,1/2)^T.
\]
The numbers $1,\alpha_1,\alpha_2$ are rationally independent. Indeed, multiply an integral relation by $Q_j=3^{j!}$. The remaining tail would have to be integral, though it tends to zero and, if either series has a nonzero coefficient, it is nonzero for arbitrarily large $j$: take $j+1$ with the corresponding parity and its term dominates the rest. Also there are integer vectors $q_j$ given by truncation with $|q_j-Q_j\alpha|=o(Q_j^{-N})$ for every fixed $N$, and $Q_j$ is odd.

For a real two-by-two matrix $B$ put
\[
 L=\{(p+Br,r):p,q\in\mathbb Z^2,\quad r=q-Ap\}.
\]
This is a full lattice of covolume one by two triangular shears. Its second projection is dense since it contains $\mathbb Z^2+\mathbb Z\alpha$, and injective since $Ap\in\mathbb Z^2$ first forces $p_1=0$ by its second coordinate, then $p_2=0$ by its first (here $p_1,p_2$ are entries of $p$). Choose $B$ outside a countable union of proper affine subspaces to make the first projection injective and dense. Indeed injectivity excludes $Br=-p$ for each nonzero label. Failure of density gives a nonzero annihilating frequency $u$ with $B^Tu=h\in\mathbb Z^2$ and $u-A^Th=k\in\mathbb Z^2$. Thus $u=k+A^Th$ ranges over a countable fixed list; each corresponding nontrivial equation on $B$ is proper.

Take the sampling domain
\[
 S=\{(x,y):0<x<1/2,\quad x^2<y<1+x^2\}.
\]
It has null boundary and, modulo null sets, is fundamental for $(\tfrac12\mathbb Z)\times\mathbb Z$ by first reducing the horizontal coordinate and then using the unit vertical interval. Thus $|S|=1/2$ and it has a lattice exponential basis. It is not convex.

## A hexagonal window

Let $w_1=(1,0)^T$, $w_2=c$, and $z=s w_1+t w_2$ with $s,t>0,\ s+t<1$. Write
\[
 v_1=w_1-z,\qquad v_2=z,\qquad v_3=w_2-z,\qquad
 W=\sum_{i=1}^3[0,v_i]
\]
up to a generic translation. The pairwise determinants in increasing index order are $t,1-s-t,s$ times $\det[w_1,w_2]=1/2$. Hence $W$ is a hexagon of area $1/2$. Choose $(s,t)$ so none of the $v_i$ is parallel to any nonzero element of the second projection of $L$. This excludes at most countably many lines, so is possible and gives (NR). Translate $W$ so its boundary misses that projection.

The hexagon is fundamental for $H=\mathbb Zw_1+\mathbb Zw_2$ modulo boundaries. Indeed in coordinates relative to this basis, points $(x,y)$ interior to $W-W=\sum_i[-1,1]v_i$ satisfy
\[
 |x|<1+s<2,\qquad |y|<1+t<2,\qquad |x+y|<2-s-t<2 .
\]
The only possible nonzero integer points left are $\pm(1,0),\pm(0,1),\pm(1,-1)$. Each is a boundary point: up to sign these are the opposite parallel-edge translations $v_1+v_2$, $v_2+v_3$, $v_1-v_3$, as seen by supporting in a direction perpendicular to $v_3,v_1,v_2$ respectively. Thus interiors do not overlap, and equal area and covolume imply covering almost everywhere; by local finiteness the closed translates cover everywhere.

The two lattice elements projecting to $w_1,w_2$ have labels $(p,q)=(0,e_1),(-e_2,0)$, part of an integral basis of $L$. Every coset modulo their span over $\mathbb Z$ has exactly one representative with second coordinate in $W$ (the boundary choice avoids ties). Let $D:\mathbb R^2\to\mathbb R^2$ be the linear map sending $w_1,w_2$ to the first coordinates of their respective lifts. The map $(a,b)\mapsto a-Db$ kills these two lifts, and the remaining two integral basis vectors project to a real basis since all four lifts are independent. Thus on the representatives this map is a bijection to a lattice; its displacement from the first coordinate is bounded by $\sup_{b\in W}|Db|$. In particular the prescribed spectrum $\Lambda_W$ is itself bounded-distance equivalent to a lattice and has density $1/2=|S|$.

## The dual sets cannot have bounded displacement

Here is the Fourier obstruction used in this example. For any nonsingular shift $t$ and $(a,b)\in L$ let $e(s)=e^{2\pi i s}$. Then, for centred squares $C_R=[-R,R]^2$,
\[
 \lim_{R\to\infty}\frac1{|C_R|}\sum_{y\in\Xi_t\cap C_R}e(b\cdot y)
 =e(-a\cdot t)\widehat{\mathbf1_S}(a). \tag{1}
\]
Indeed $e(b\cdot y_\ell)=e(-a\cdot x_\ell)$ for $\ell\in L^*$. Periodize the function $\mathbf1_{S+t}(x)e(-a\cdot x)\psi(y)$ by $L^*$, with $\psi$ a nonnegative continuous compactly supported unit-mass function in the unit disk. Average the periodization $\sum_{\ell\in L^*}\mathbf1_{S+t}(x_\ell)e(-a\cdot x_\ell)\psi(y_\ell-v)$ over $v\in C_R$. It tends to the full Haar integral by trigonometric approximation and the absence of nonzero characters in $L$ annihilating the second factor. The periodization is Riemann measurable on the torus; one passes from continuous functions by upper and lower continuous approximation of its real and imaginary parts, using boundary nullity. Unfolding and unit covolume give the right side of (1). The discrepancy from the displayed finite sum is supported in the unit boundary strip, containing $O(R)$ labels by uniform separation, which proves (1).

If $\Xi_t$ is within bounded displacement $M$ of a lattice of density $1/2$, then for all $(a,b)\in L$ with $0<|b|$ below the shortest nonzero frequency of the reciprocal lattice,
\[
 |\widehat{\mathbf1_S}(a)|\le \pi M |b|. \tag{2}
\]
In fact the lattice exponential average vanishes at such $b$ (translate by one lattice vector on which the character is not 1; the boundary discrepancy is negligible). Matched phases differ by at most $2\pi M|b|$, and the $M$-width boundary strip is again negligible. Multiply by the density and use (1).

Now take $p=Q_j e_1,\ q=q_j$, giving $b_j=q_j-Q_j\alpha$ and $a_j=Q_j e_1+B b_j$. The nonzero $b_j$ decay faster than any inverse power of $Q_j$. Since $S$ has unit vertical fibres and $Q_j$ is odd,
\[
 |\widehat{\mathbf1_S}(Q_j e_1)|=1/(\pi Q_j).
\]
The Fourier transform of a bounded finite-volume set is Lipschitz, so at $a_j$ its modulus is at least $1/(2\pi Q_j)$ eventually. This contradicts (2). Thus the dual sets are not bounded-distance equivalent to the required lattice, and [the higher-rank theorem](riesz-higher-bd.md) rules out a Riesz basis of $L^2(S)$ with spectrum $\Lambda_W$. This illustrates the force of the dual condition even with correct density, bounded displacement on the primal side and both bodies separately admitting lattice bases.
