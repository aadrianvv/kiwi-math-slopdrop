# Every centrally symmetric simplicial convex 3-polytope has an exponential Riesz basis on its boundary

**Theorem.** Let $P$ be any full-dimensional centrally symmetric convex polytope in $\mathbb R^3$ with triangular facets. Surface measure on $\partial P$ admits a Riesz basis of exponentials. No generic-position, rationality or transversality assumption is needed.

This concerns the boundary and does not assert anything about Riesz bases for volume measure. [Iosevich–Lai–Liu–Wyman](https://arxiv.org/abs/1905.07032) proved Fourier frames for general polytope boundaries; the added assertion here is a Riesz basis, not just a frame. In contrast, [Debernardi–Lev](https://arxiv.org/abs/1907.04561) concern volume measure. We give a self-contained construction apart from standard graph facts and elementary Hilbert-space and Fourier facts. Write $e(s)=\exp(2\pi\mathrm i s)$ and $J(s)=\int_0^1e(st)\,dt$. Translate the centre to zero.

## 1. Matching and folding

Group opposite triangles into classes $\{T,-T\}$. In the graph on classes, join two classes when they have facets sharing an edge. This is a simple cubic graph: there are no loops, and the three neighbours of a given triangle belong to different classes since any two of its edges intersect while opposite facets are disjoint. The graph is connected and bridgeless. In fact any cut by one edge would lift to a cut by at most two edges in the graph of the polar $3$-polytope, impossible by $3$-connectivity (Balinski's theorem) and the standard inequality between vertex and edge connectivity. By [Petersen's perfect-matching theorem](https://doi.org/10.1007/BF02392606), a bridgeless cubic graph has a perfect matching.

For each matched pair choose facets $T,A$ sharing the edge $[U,V]$. Write $v_T,v_A$ for the affine functions taking values $0,1$ on $T,-T$ and $A,-A$ respectively. Each takes values in $[0,1]$ throughout the body. On $T$ choose coordinates $(s_T,t_T)$ sending $U,V$ and the remaining vertex to $(0,0),(0,1),(1,1)$, respectively. Extend each coordinate to a global affine function taking value $1/2$ at the centre. This is possible uniquely since the centre is off the supporting plane. On $-T$ the coordinates are therefore complementary to those on $T$ under central inversion. They identify the two facets, up to null sets, with the two halves $0\le s_T\le t_T\le1$ and $0\le t_T\le s_T\le1$ of the square. Use the same prescription on $A$ with the same $U,V$ in that order. We may use parameter-area measure on each face, equivalent by positive constant factors to the prescribed area measure. The same coordinates on each class will serve both when it is a target and when it is an anchor.

Use $s=s_A,t=t_A$ on $A,-A$, and put $h=v_A={\bf1}_{s>t}$ there. Any affine form vanishing on both $[U,V]$ and $[-U,-V]$ is a multiple of $s_A-v_A$: the two lines span an affine plane and the displayed form vanishes there but is nonzero at the third vertex of $A$. In particular there are constants $a,b,\alpha$ such that as affine forms in space
$$
     s_T=s_A+a(s_A-v_A),\quad
     t_T=t_A+b(s_A-v_A),\quad
     v_T=v_A+\alpha(s_A-v_A).
 \tag{1}
$$
Evaluating at the third vertex of $A$ shows $0<\alpha\le1$, since this vertex is not in the supporting plane of $T$. When the roles interchange there are analogous formulas, possibly with different constants.

## 2. A reference basis with horizontal freedom

Use on each folded pair the reference functions
$$
      e(\lambda s + m t),\qquad
      \lambda=2k+g,\quad g\in\{\delta,-\delta\},\quad
      m=l+\theta_{k,g},\qquad k,l\in\mathbb Z,\quad \delta=1/6 .
 \tag{2}
$$
The shifts $\theta_{k,g}\in[0,1)$ may be chosen separately for every class and vertical layer $(k,g)$. This is a Riesz basis of the square with uniform bounds. To see the inverse, split $s=(x+b')/2$ with $b'=0,1$, apply the inverse of the constant matrix of columns $(1,e(g/2))^t$, remove $e(g x/2)$ and take ordinary Fourier coefficients in $x$. In each retained layer use the shifted orthonormal Fourier basis in $t$. In particular a reading at any slot means a dual coefficient depending only on the shift of its own layer. We shall lock each layer permanently the first time we use it.

We record the vertical reading at layer $k',g$ of $e((2k+g)s)f(s)$. It is
$$
 \int_0^1 e((k-k')x)\left[D_g f(x/2)+E_g f((x+1)/2)\right]\,dx,
 \quad
 D_g=\frac{-e(-g/2)}{e(g/2)-e(-g/2)},\qquad
 E_g=\frac{e(g/2)}{e(g/2)-e(-g/2)} .
 \tag{3}
$$
Indeed the $g$ row of the inverse two-by-two matrix divides the difference of the second input and $e(-g/2)$ times the first by $e(g/2)-e(-g/2)$. We have $D_g+E_g=1$ and $D_g-E_g\ne0$.

## 3. One target and its anchor readings

Fix a slot (2) on $T,-T$. Its phase in space is $\lambda s_T+m t_T$. Every raw phase in this block will take the form
$$
        \lambda s_T+m t_T+n v_T,\qquad n\in\mathbb Z .
 \tag{4}
$$
Thus the target is **exactly the same function on both triangles** for all the columns. By (1), on $A,-A$ their exponentials equal
$$
    e\big(\lambda s+m t+(\lambda a+m b+n\alpha)(s-h)\big);
$$
the term $n h$ was an integer.

Choose an initial integer $n_0$ making
$$
         u=\lambda a+m b+n_0\alpha,\qquad |u|\le\alpha/2 .
$$
We will use several more integers. First describe their ideal readings. For a late positive integer centre $K$ take a finite set $F$ of positive integers. For each $q\in F$ the ideal ordinary column has parameter $u+2(K+q)$ in place of $\lambda a+m b+n\alpha$ on the anchor, and the ideal extra has parameter $u+2K+\alpha$. Reserve the anchor slot at vertical layer $(k+K+q,g)$ and horizontal frequency $m+u$ for each $q\in F$, locking the fresh shifts to make those slots available.

After the horizontal reading at $m+u$ the ordinary columns have constant multiplier
$$
   \int_0^1 e(u(s-h-t))\,dt=J(-u).
$$
Indeed $s-h-t$ runs once through $[-1,0]$, up to endpoints, as $t$ ranges over the two subintervals split at $s$. The integral even-integer shift $2(K+q)$ contributes only its vertical modulation. By (3) the ordinary matrix of reserved readings is $J(-u)$ times the identity, with $|J(-u)|$ bounded below uniformly. For the extra column the corresponding multiplier after removing $e((\lambda+2K)s)$ is
$$
   f(s)=\int_0^1 e((u+\alpha)(s-h)-u t)\,dt .
$$
This is smooth on the closed interval, by splitting at $t=s$, with uniform derivative bounds through order two. Directly
$$
    f(0)=f(1)=J(-u),\qquad
    f(1/2)=J(-u)\frac{\cos(\pi(u/2+\alpha))}{\cos(\pi u/2)} .
$$
For instance split the midpoint integral into its two halves and use the even sinc form of $J$. Their endpoint and midpoint values differ uniformly for fixed $\alpha$: equality of the cosines would require $\alpha\in2\mathbb Z$ or $u+\alpha\in2\mathbb Z$, both impossible for $0<\alpha\le1$, $|u|\le\alpha/2$. Compactness gives a positive gap. By (3) and two integrations by parts, the ideal extra readings at $q\in F$ are
$$
       b_q=\frac{\kappa}{q}+O(q^{-2}),\qquad
       \kappa=\frac{(D_g-E_g)(J(-u)-f(1/2))}{2\pi\mathrm i}.
 \tag{5}
$$
In particular $|\kappa|$ is uniformly bounded below.

## 4. Integer returns with quantitative control of the inverse

Choose a desired large gain parameter $L$, and then $\epsilon>0$ small enough in terms of it and of the fixed surface. We require $\epsilon<1/10$. For the given $\alpha$ the set
$$
      \mathcal D=\{j\in\mathbb Z:\operatorname{dist}(2j,\alpha\mathbb Z)<\epsilon\}
$$
has bounded gaps. For a rational rotation it contains the multiples of a fixed integer; for an irrational one use a finite subcover by translates of a neighbourhood of zero under the rotation by $2/\alpha$ on the circle. Choose $B$ such that every integer interval of length $B$ meets $\mathcal D$. For a given late $K$ take one $q_j\in[2Bj,2Bj+B)$ with $K+q_j\in\mathcal D$ for each $j=1,2,\ldots$, stopping at the first $J'$ for which $F=\{q_1,\ldots,q_{J'}\}$ satisfies
$$
           L\le\sum_{q\in F}\frac1q\le L+1.
$$
This is possible since $q_j\le3Bj$. Once $L,\epsilon$ are fixed the cardinality and maximum of $F$ are bounded independently of $K$ and of the target slot. Further,
$$
  \max_{q\in F}\sum_{p\in F}\frac1{1+|p-q|}
     \le 1+\frac2B\sum_{j=1}^{J'}\frac1j
     \le 1+6\sum_{q\in F}\frac1q=O(1+L).
 \tag{6}
$$
The implied constant does not grow with $B$. Here the spacing uses $|q_j-q_i|\ge B|j-i|$.

Choose $K$ arbitrarily late in $\mathcal D$. For each ordinary index take $n=n_0+R_q$ with $|\alpha R_q-2(K+q)|<\epsilon$, and for the extra take $n=n_0+R_*+1$ with $|\alpha R_*-2K|<\epsilon$. These are actual integers in (4), leave the target exact, and are distinct since the ideal parameters differ by at least one. Denote by $P$ and $b'$ the actual ordinary matrix and extra vector at the reserved anchor readings. We have
$$
 |P_{pq}-J(-u){\bf1}_{p=q}|\le\frac{C\epsilon}{1+|p-q|},\qquad
 |b'_p-b_p|\le\frac{C\epsilon}{1+p}.
 \tag{7}
$$
Indeed, remove the ideal even-integer vertical modulation in each column. The horizontal multiplier in §3 now has an additional phase coefficient of absolute value below $\epsilon$ multiplying $s-h$. Splitting the defining integral at $t=s$ shows its change in $C^1[0,1]$ is $O(\epsilon)$ uniformly. Apply (3) and integrate once by parts. No continuity across the endpoints of the resulting folded function is needed.

By (6)–(7) the perturbation of $P$ has both absolute row and absolute column sums $O(\epsilon(1+L))$, hence this bound holds in the $\ell^2$ and $\ell^1$ operator norms. The perturbation of $b$ has $\ell^1$ norm $O(\epsilon(1+L))$ and $\ell^2$ norm $O(\epsilon)$. Choose $\epsilon$ so small that the inverse is uniformly bounded in both norms. With $r=P^{-1}b'$ we obtain
$$
   \|r\|_2=O(1),\qquad
   \|r-J(-u)^{-1}b\|_1=O(\epsilon(1+L)^2).
$$
All constants here are independent of $L$ when $\epsilon(1+L)$ is sufficiently small. In view of (5), taking $L$ sufficiently large and $\epsilon$ sufficiently small after it gives
$$
             \left|G\right|\gtrsim L,\qquad
             G=1-\sum_{q\in F} r_q .
 \tag{8}
$$
There are finitely many matched directions, so all these bounds can be imposed simultaneously.

For target datum $u'$ and vector $w$ of reserved anchor data use coefficients
$$
     z_*=\frac{u'-\sum_{q\in F}(P^{-1}w)_q}{G},
     \qquad z=P^{-1}w-r z_* .
$$
This is a square change with norms and inverse norms bounded uniformly for fixed $L,\epsilon$. The target sum equals $u'$ and the reserved readings equal $w$. When $w=0$, the raw coefficient norm is $O(|u'|/L)$.

## 5. Infinite choice and inversion

Enumerate the reference indices of every class before choosing any shifts. Repeatedly take the first index not used as a target or reserved, locking its layer with any shift if still free. Choose $K$ sufficiently late that all reserved layers are fresh, and lock their shifts as in §3. Only finitely many layers have been locked at any finite stage. Every index is eventually used exactly once, and any remaining free shifts can be fixed arbitrarily.

On each face not in the target class, the linear part of $v_T$ restricts nontrivially: for a convex polytope there are at most two opposite parallel facets in a fixed direction, here exactly the target pair. Within a block the corresponding projected frequencies have fixed minimum spacing since their integer multipliers are distinct. Between blocks require distance at least one on each common nontarget plane from all previous nontarget projections. This is possible since all new multipliers escape as $K\to\infty$ in $\mathcal D$. Hence over all blocks the raw nontarget synthesis in reference coordinates has norm bounded independently of $L,\epsilon$: on each bounded face use the standard separated-frequency Bessel estimate by smooth majorization and the Schur test, then apply the uniformly bounded reference inverse.

Require also that the raw interactions with reserved slots of other blocks have Hilbert–Schmidt norm at most any prescribed $\tau>0$. At stage $l$ require the newly introduced entries in both directions to have total squared modulus $\le\tau^2 2^{-l}$. New raw columns tested against old reserved readings tend to zero by Riemann–Lebesgue on nontarget faces; on their own class they hit only the chosen fresh slot. Old columns tested at escaping new reserved layers tend to zero uniformly in all new shifts: their inverse vertical expansion has square-summable $L^2([0,1]_t)$ layers independent of those shifts, and horizontal expansion inside each layer is unitary. Since the number of columns and rows in each block is bounded once $L,\epsilon$ are fixed, these conditions are compatible.

In reference coordinates the resulting synthesis after the coefficient changes has form
$$
      (w,u')\longmapsto
           (w+R(w,u'),\ u'+C w+E u').
$$
The bound on interactions gives $\|R\|\le C_{L,\epsilon}\tau$. We have $\|C\|\le C_{L,\epsilon}$, $\|E\|=O(1/L)$ by the nontarget Bessel estimate and the raw gain for target-only data. Choose $L$ first so the last bound is below $1/2$, then fix $\epsilon$ as above. Finally take $\tau$ sufficiently small to preserve invertibility of the triangular operator omitting $R$. Composing with reference synthesis and undoing the uniformly invertible input changes proves the Riesz basis assertion; the resulting lower bound also precludes duplicate frequencies.

In particular the regular octahedron is included. Here the harmonic return construction avoids both a global angular nondegeneracy requirement and any need for individual area bases on triangular faces.
