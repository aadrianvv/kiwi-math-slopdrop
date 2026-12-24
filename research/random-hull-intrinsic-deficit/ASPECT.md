# Aspect ratio and the unrestricted infimum

A quantitative supplement to the [sharp fast-power theorem](FAST.md). It uses its §§1–6. Here the body in the infimum **can depend on the sample size**. The unrestricted infimum differs from the order attainable by a single fixed body.

Continue to fix $1<j<d$, $f=j-1$, $k=d-j$, $\beta=2/(k+2)$ and $\gamma=1-\beta$. Write $t=1/n$, and take any of the three relative deficits $D_j(K,n)$ in §1, with any fixed positive moment order $p$ in the random models. For $M\ge2$ let $I(M,n)$ be the infimum of that deficit over $B\subset K\subset MB$. Equivalently we allow a translation and a common scaling of this sandwich, since the deficits are relative. Write $I(\infty,n)$ for the infimum over all convex bodies.

**Proposition.** There are constants depending only on $d,p$ such that uniformly for $M\ge2$ and large $n$,
$$
 \begin{split}
      I(M,n)&\ \gtrsim_{d,p}\ t(\log n)^f+t^\beta M^{-\gamma},\\
      I(M,n)&\ \lesssim_{d,p}\ t(\log n)^f+
            t^\beta M^{-\gamma}
                \left(1+M^{-\gamma}
                         \exp\!\left(C_d\sqrt{\log n\,\log\log n}\right)\right).
 \end{split} \tag{A1}
$$
In particular, for any fixed $\kappa>0$ and $M\ge n^\kappa$, the two terms in the first line give the exact order up to factors, with the cutoff on $n$ now also allowed to depend on $\kappa$. The crossover occurs at $M=n/(\log n)^{f/\gamma}$, and
$$
                     I(\infty,n)\asymp_{d,p}(\log n)^{j-1}/n.
$$
There is still no sharp constant-factor assertion in (A1) for bounded $M$.

### A.1. The two lower bounds

Fix a $j$-plane $E$ and put $C=\pi_E K$. The projected uniform distribution has density bounded by $2^d/|C|_j$. Indeed for any fiber, the fibers over the half-sized homothetic copy of $C$ about its base point contain translates of half that fiber by convexity. Integrate their volumes. A projected cap of relative volume at most $c_d/n$ therefore lifts to a cap of relative volume at most $1/(2n)$. Every point of the corresponding projected wet part is missed with probability bounded below in the random models, and is excluded by the floating-body projection. The [Bárány–Larman wet-part lower bound, Bárány's survey Theorem 6.3, p.344](https://www.renyi.hu/~barany/cikkek/113.pdf#page=6) gives relative wet volume at least $c'_d t(\log n)^f$. Integrate in $E$ by Cauchy–Kubota. To cover $p<1$, divide the total missed projected wet volume, integrated over the planes, by the total integrated wet volume. This random fraction lies in $[0,1]$ and has expectation bounded below, hence exceeds a fixed positive constant with probability bounded below.

For the second term use John's ellipsoid to write, after translation and rotation,
$$
         K=A L,\qquad B\subset L\subset d B,\qquad
         A=\operatorname{diag}(a_1,\ldots,a_d),\quad
                 a_1\ge\cdots\ge a_d>0.
$$
Width comparison with the prescribed sandwich gives $a_1/a_d\le dM$. We have $V_j(K)\lesssim_d\prod_{r=1}^j a_r$ since every $j$-projection of $dAB$ has at most this order of volume, by the exterior-power norm of $A$.

Consider the open chart of planes given by the row spaces of $[I_j\ G]$, where $G$ is a $j$-by-$k$ matrix with entries in $(-1,1)$. Haar measure has density bounded below by a positive dimensional constant there relative to Lebesgue measure in the entries: this is a smooth full-rank chart on a neighborhood of the closed cube, and the invariant Riemannian volume is Haar up to normalization. Split coordinates of $L$ as $(x,z,y)\in\mathbb R^f\times\mathbb R\times\mathbb R^k$. Projecting $A(x,z,y)$ is equivalent to the coordinates
$$
                     (x+Qy,\ z+p'\cdot y),\qquad
     Q_{rs}=G_{rs}a_{j+s}/a_r,\quad
     p'_s=G_{js}\alpha_s,\qquad
     \alpha_s=a_{j+s}/a_j ,
$$
followed by the invertible map of absolute determinant
$\prod_{r=1}^j a_r/\sqrt{\det(I_j+GG^*)}$.
Indeed orthonormalize the rows of $[I_j\ G]$. This determinant is comparable to $\prod_{r=1}^j a_r$ uniformly on the chart.

For fixed first $f$ rows shear $L$ using $x\mapsto x+Qy$; inner and outer radii remain dimensionally controlled since $|Q_{rs}|\le1$. Use the slice argument of §2 with slopes now uniform in $\prod_s[-\alpha_s,\alpha_s]$. In its sum-and-difference argument replace $(p'_s,y_s)$ by $(p'_s/\sqrt{\alpha_s},\sqrt{\alpha_s}y_s)$. The Jacobian is one and the monotonicity scalar product is unchanged. The sum coordinate now ranges over a box of volume $O_d(\prod_s\sqrt{\alpha_s})$, whereas the difference fibers retain diameter $O(\sqrt h)$. Dividing by slope-box volume, the average relative volume of the full top layer is therefore at most
$$
         C_d h^{1+k/2}\prod_s\alpha_s^{-1/2}
                     \le C'_d h^{1+k/2}M^{k/2}.
$$
Taking $h=c_d t^\beta M^{-\gamma}$ with a sufficiently small constant gives relative layer mass below $1/(2n)$ for at least half the last rows. The projected volume loss in the good cases is at least a constant times $h\prod_{r=1}^j a_r$ by the determinant above. As in §2, emptiness for a positive fraction of planes with probability bounded below handles all random moments; supergradients give the deterministic result. This proves both lower bounds in (A1).

### A.2. A flat cube and the angular construction

Use the $j$-dimensional cube $Q=[-1,1]^j\times\{0\}^k$ and $0<\rho\le1$. With the construction of §3 starting at this $Q$ put
$$
           Z=\sum_{i\ge1}c_iP_i,\qquad K=Q+\rho Z,\qquad
           S_i=Q+\rho\sum_{\ell\le i} c_\ell P_\ell .
$$
The initial polytope is lower-dimensional in the ambient space but its projection to almost every $j$-plane has dimension $j$. Thus §§3–4 continue to hold: the initial coordinate list and normal test use only finitely many vertices, the positive factor $\rho$ leaves all sums of face direction spaces unchanged, and all surface-area comparisons in §4 are on the projections. In particular
$$
 \begin{gathered}
        Q+\rho B\subset K\subset Q+2\rho B,\qquad
          |K|_d\asymp_d\rho^k,\qquad V_j(K)\asymp_d1,\\
    A\lesssim_d \rho c_i r_W\quad (i\ge1),\qquad
    T+\rho B_i(B-u)\subset K .
 \tag{A2}
 \end{gathered}
$$
Here $A$ is the projected simplex area in a new facet at level $i$, $T$ the lifted simplex and $u$ the outer unit normal. The retained-ball inclusion holds also at $i=0$. The total projected facet area after level $N$ is $O_d(B_N)$ uniformly in $\rho$: indeed $S_N$ contains $\rho c_1B$, while $K\subset S_N+2\rho B_N B$, and all diameters are bounded.

First handle the interior of the projected cube. At $x=(x_1,\ldots,x_j,0)\in Q$ the symmetric volume in $K$ is at least $c_d\rho^k\prod_{l=1}^j(1-|x_l|)$ by $Q+\rho B\subset K$. For any projection the projected miss at $\pi_E x$ implies the full miss at $x$. Using the symmetric-region test of §5, and the same Minkowski or first-moment argument there, the cost integrated over $\pi_E Q$ is bounded by
$$
 C_{d,p}\int_{[0,1]^j}\exp(-c_{d,p}n u_1\cdots u_j)\,du
                          \lesssim_{d,p} t(\log n)^f.
$$
The projection Jacobian on the cube is at most one. For the integral, the product of $j$ independent uniforms has density $(-\log r)^{j-1}/(j-1)!$ on $(0,1)$, by summing their negative logarithms. Substitute $s=nr$. The same bound holds in the floating model.

### A.3. Integration by nearest boundary rather than radial rays

Let $C=\pi_E K$ for a plane as in §4. Each point $y\in\operatorname{int} C\setminus\pi_E Q$ has distance $h$ to the boundary satisfying $0<h\le2\rho$ by separation from $\pi_E Q$ and (A2). Let $z$ be a nearest boundary point. Then the closed ball of radius $h$ about $y$ is in $C$ and tangent at $z$, so $z$ has unique unit normal $u=(z-y)/h$.

For clarity, up to volume zero it suffices to integrate over $y=z-hu$ with $z$ in the listed projected facet simplices and $0<h\le2\rho$, restricting to those pairs for which the ball about $y$ is in $C$. The Jacobian on each flat facet is one. To check the possible residual boundary-null set, fix $h>0$. On the boundary points admitting this interior ball the map $z\mapsto z-hu$ is $1$-Lipschitz. Indeed for two such contacts $z_i=y_i+hu_i$ the vectors $u_i$ are outer normals at $y_i$ of the eroded set $C\ominus hB_E$, with $B_E$ the unit ball of $E$. Hence $(u_1-u_2)\cdot(y_1-y_2)\ge0$ and $|z_1-z_2|\ge|y_1-y_2|$. A residual set of zero $(j-1)$-area therefore gives zero area on every distance level. Apply coarea to the distance from $\partial C$, whose gradient has norm one almost everywhere inside: at differentiability points this follows by moving toward a nearest boundary point. Equivalently apply this argument to the complement of the countable union of images from the compact facet simplices with the closed ball condition and $0\le h\le2\rho$, so all sets in the coarea calculation are measurable.

For a facet simplex lift $z$ to $z^*\in T$ by its barycentric coordinates $s_0,\ldots,s_f$, with $s_0$ largest. We claim that $y$ has some lift $y^*$ whose symmetric volume in $K$ is at least
$$
               c_d A\left(\prod_{l=1}^f s_l\right)
                            h^{1+k/2}(\rho B_i)^{k/2}.
 \tag{A3}
$$
For $h\le\rho B_i$ use $y^*=z^*-hu$ and (A2). The ball term of the retained capsule allows a normal interval of half-length $h/4$ at this depth and transverse radius $c\sqrt{h\rho B_i}$ in the $k$ directions perpendicular to the lifted simplex and $u$. Indeed at normal depth $w\in[3h/4,5h/4]$ the allowed squared transverse radius is $2\rho B_i w-w^2\gtrsim h\rho B_i$. Use the same independent simplex variations as in §5.

For $\rho B_i<h\le2\rho$, write $z^*=q+\rho\zeta$ with $q\in Q$, $|\zeta|\le2$. Since $q+\rho B\subset K$, convexity gives a ball of radius $h/8$ in $K$ with center
$$
               w=(1-h/(8\rho))z^*+(h/(8\rho))q,
                      \qquad |\pi_E w-z|\le h/4 .
$$
Take an arbitrary lift $x\in K$ of the projected point
$$
           y+\tfrac14(y-z)+\tfrac14(y-\pi_E w).
$$
It exists because its distance from $y$ is at most $9h/16<h$. Then $y^*=z^*/6+w/6+2x/3$ projects to $y$. Using the simplex variations in the first term and the ball in the second in all $k+1$ directions perpendicular to the lifted simplex gives symmetric volume at least $c_d A(\prod_{l=1}^f s_l) h^{k+1}$. This suffices for (A3).

Divide (A3) by $|K|_d\asymp_d\rho^k$. As in §5, integrating the pointwise miss bound first in $h$, then on the simplex, now costs at most
$$
                   C_{d,p}t^\beta \rho^\gamma B_i^{-\gamma} A^\gamma.
$$
The initial projected cube facets contribute $O_{d,p}(t^\beta \rho^\gamma)$ in total. All later levels through $N$ have the extra factor $\rho^\gamma$ by the area bound in (A2), so the same patch sum as §6 costs at most
$$
               C_{d,p}t^\beta \rho^{2\gamma}
                         \exp(C_d N\log(N+1)).
$$
The remaining normal prisms have volume at most $2\rho$ times the tail facet area. Take the same $N$ as in §6. After integrating over the planes this proves the upper bound with $\rho$ in place of $M^{-1}$.

Finally, if $M\ge\sqrt j+2$ take $\rho=(\sqrt j+2)/M$, and dilate by $1/\rho$; then $B\subset K/\rho\subset MB$. For $2\le M<\sqrt j+2$ use the original example (2) directly. This proves (A1). $\square$
