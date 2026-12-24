# Exponential Riesz bases on the octahedron surface

The boundary of every affine image of the regular octahedron admits an exponential Riesz basis for surface measure. As usual the affine reduction is by transposing the frequency change and using equivalent measure norms. This is a surface-measure statement, not an assertion about volume measure.

Write $e(t)=\exp(2\pi\mathrm i t)$. Use the three-dimensional affine hyperplane $\sum_{i\in\mathbb Z/4} v_i=2$ and the hypersimplex $0\le v_i\le1$ there. Its vertices are the six permutations of $(1,1,0,0)$: any point with a fractional entry has at least two such entries, so can be perturbed in both directions. The three pairs are antipodal about $(1/2,\ldots,1/2)$ and representatives of the three centred pairs are orthogonal of equal length, giving the regular octahedron. Affine phases in the four variables restrict to ordinary exponentials up to unit constants in the affine three-space.

## 1. Four folded reference systems

Let $F_i$ consist of the two faces $v_i=0,1$ together; all intersections between different $F_i$ are area-null. On $F_i$ the two coordinates
$$
     s=v_{i-1},\qquad t=v_{i+1}
$$
identify the pair with the unit square up to null sets. Indeed $v_i=1$ for $s+t<1$, $v_i=0$ for $s+t>1$, and $v_{i+2}=2-s-t-v_i$. Use the equivalent parameter area on both halves.

Fix $\delta=1/6$ and use the square reference functions
$$
     e(\lambda s+m t),\qquad
     \lambda=2k+g,\quad m=l+g,\qquad
     k,l\in\mathbb Z,\quad g\in\{\delta,-\delta\}.
 \tag{1}
$$
They form a Riesz basis: in $s$ split into $s=(x+b)/2$, $b=0,1$, invert the constant matrix of columns $h(g)=(1,e(g/2))^t$, remove $e(g x/2)$ and take ordinary Fourier coefficients in $x$. In each retained layer use the shifted orthonormal Fourier basis in $t$. Both $\beta_g$ defined by
$$
     h(g+1)=\beta_g h(g)+\beta'_g h(-g)
$$
are nonzero by the two-by-two Vandermonde determinant, since $g+1\not\equiv -g\pmod{2}$. Consequently an $s$-frequency $2J+g+1$ has readings at $2(J+n)+g$ equal to $\beta_g J_0(1/2-n)$ with $J_0(a)=\int_0^1 e(ax)\,dx$. Readings always mean inverse synthesis coordinates, not ordinary inner products with (1).

## 2. A cyclic placement with synchronized residues

For one target slot $(\lambda,m)$ of $F_i$ in (1), use phases
$$
     \lambda v_{i-1}+m v_{i+1}+(2K+2n)v_i,\qquad 1\le n\le N,
$$
and one extra with $2K+1$ in place of $2K+2n$. Here $N$ is fixed large, and $K$ will be taken arbitrarily late for each block. All give exactly the target slot on both faces in $F_i$.

On $F_{i+1}$, with coordinates $(v_i,v_{i+2})$, substitute $v_{i-1}=2-v_i-v_{i+1}-v_{i+2}$. The term $(m-\lambda)v_{i+1}$ has integer values because the two frequencies have synchronized residues. Thus the ordinary columns give the individual reference slots on this pair
$$
      (2K+2n-\lambda,-\lambda)
$$
times $\omega=e(2\lambda)$, using residue $-g$. Reserve these $N$ slots. The extra has readings there $\omega R_n$, where $R_n=\beta_{-g}J_0(1/2-n)$: the $t$ frequency is precisely $-\lambda$ in each of the selected layers. No single unreserved reference function needs to be extended directly to all other planes.

For reserved data $w_n$ and target datum $u$, choose raw coefficients
$$
    G=1-\sum_{n=1}^N R_n,\qquad
    z_*=\frac{u-\omega^{-1}\sum_n w_n}{G},
    \qquad z_n=\omega^{-1}w_n-R_n z_*.
$$
This gives the exact target and the exact reserved readings in the block. The numbers $R_n$ are a fixed nonzero constant depending only on the residue times $(1/2-n)^{-1}$, hence $\sum_n |R_n|^2=O(1)$ and $|G|\gtrsim\log N$ uniformly over both residues for large $N$. The changes are square isomorphisms uniformly bounded together with their inverses for fixed $N$. When $w=0$ the raw norm is $O(|u|/\log N)$.

## 3. Infinite assembly

Enumerate the reference slots of all four pairs; repeatedly choose the first slot not yet used as target or reserved, taking $K$ so late that its $N$ reserved slots are all fresh. Thus every index is used once. On every face outside the target pair the coordinate $v_i$ is nonconstant, so the projected frequencies of this block have a fixed minimum separation on each such face, and all escape as $K\to\infty$. Require distance at least one from the finitely many earlier nontarget projections on each common nontarget face. It follows that the raw nontarget synthesis in reference coordinates is bounded independently of $N$: on each bounded face use the standard separated-frequency Bessel estimate by smooth majorization and the Schur test, then apply the bounded inverse reference synthesis.

For any $\tau>0$ require also that all raw interactions with other blocks' reserved slots have Hilbert–Schmidt norm at most $\tau$. At step $l$ require the newly introduced entries in both directions to have total squared modulus $\le \tau^2 2^{-l}$. New raw columns tested against old reserved readings tend to zero by Riemann–Lebesgue on nontarget faces; on their own target pair they hit only the chosen fresh slot. Old columns tested at escaping new reserved slots tend to zero by square summability of their reference coefficients.

The changed synthesis in reference coordinates has form
$$
   (w,u)\longmapsto
     \big(w+R(w,u),\ u+B w+E u\big),
$$
with $\|R\|\le C_N\tau$, $\|B\|\le C_N$ and $\|E\|=O(1/\log N)$. Choose $N$ so $\|E\|<1/2$ and then $\tau$ small enough to preserve invertibility of the triangular operator omitting $R$. Composing with reference synthesis and undoing the input isomorphism proves the claim. In particular no actual frequencies repeat.
