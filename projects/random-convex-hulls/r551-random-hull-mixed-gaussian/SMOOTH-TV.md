# Mixed total variation for all intrinsic volumes of a smooth Poisson hull

Use the smooth Poisson model and reduced vector $Y_n^*$ of the [covariance theorem](GRYGIEREK.md): the coordinates $nV_j$ for $1\le j\le d$ and the first $r=\lfloor d/2\rfloor$ face counts. The body is fixed and has $C^2$ boundary and positive Gauss curvature, $n$ is the Poisson intensity, and $M=n^{(d-1)/(d+1)}$.

Let $R_*$ round the last $r$ coordinates of a vector to the nearest integers, leaving the first $d$ unchanged.
For the Poisson model above, some $\eta_d>0$ satisfies
$$
 d_{\rm TV}\left(\mathcal L(Y_n^*),\mathcal L(R_*Z_n)\right)
 \lesssim_K M^{-\eta_d},
 \qquad Z_n\sim N(\mathbb EY_n^*,\operatorname{Cov}Y_n^*).
 \tag{13}
$$
This uses the [direct smooth comparison](DIRECT-D3.md), not a convergence rate for the covariance.

Use the active sites from [the covariance theorem, §6](GRYGIEREK.md). Group the active sites before looking at hidden positions, using only the revealed data. In each group, first take $d$ sites with simplex configurations at $d$ distinct
positive heights. Vary the $d$ heights independently and keep the other
hidden coordinates in small neighborhoods of their prototypes. The map
to the sum of the continuous gains has nonsingular Jacobian uniformly
near the chosen data. Here is a check of differentiability, since
plain continuity in the covariance proof would not suffice. Write the wall plane
as $v=b+l\cdot u$, the top as $(u_0,b+l\cdot u_0+h)$, and keep fillers
strictly inside. Subtract $b+P_F l\cdot P_Fu$ from the last projected
coordinate and set $q=h q'-P_E l$. This affine shear has determinant
one in projection coordinates. The covariance proof’s formula (4) for a single gain becomes
$$
 c_{dj} h^{d-j+1}
 \int\!\!\int D_j(F,q';W'_{\rm hor},u_0)
 (1+a^2|h q'-P_E l|^2)^{-(d+1)/2}\,dq'\,dF ,
$$
where $D_j$ is the projected gain from the flattened horizontal wall
and the top at $(u_0,1)$. It has common bounded slope support independent
of height by the argument above. Differentiation in $h$ is consequently
valid, with derivative continuous down to $a=0$ and the nominal data.
The limiting nominal Jacobian has rows
$( (d-j+1)b_j h_k^{d-j})_{k=1}^d$, a row-scaled Vandermonde.

Thus the sum of these $d$ continuous increments has, on the simplex
count event, a density component bounded below on a fixed ball.
In detail let $A$ be the nonsingular Jacobian at the prototype. On a
small common closed ball of height parameters the derivative differs
from $A$ by at most $1/(2\|A^{-1}\|)$. The image then contains a ball
about the prototype image of uniformly positive radius: solve for each
nearby target $y$ by contraction of $h\mapsto h+A^{-1}(y-F(h))$ on
the ball, shrinking all auxiliary neighborhoods so the center image
has sufficiently small displacement. This also gives injectivity there;
the Jacobian determinant is bounded above. Integrating the change-of-
variables lower bound over the other coordinates proves the density
assertion.

Use one additional active site for the covariance proof’s count types (12), including the
simplex. Choose these extra prototypes with sufficiently small positive
heights that their continuous gains lie within a quarter of the radius
of the preceding ball, also after small perturbations. This is possible
by scaling all heights down at a nominal wall (the same $h^{d-j+1}$
factor applies to any fixed patch). These are finitely many further
configurations; choose the cylinder's lower endpoint sufficiently small
and the wall perturbations sufficiently small at the outset. The image
ball from the first $d$ sites depends on the geometric height
neighborhoods, not on this density normalization. Consequently each
group of $d+1$ active sites has a sum law dominating a uniform positive
fraction of the product of a continuous uniform distribution on a fixed
cube in $\mathbb R^d$ and an independent uniform distribution on
$d A_0+\{A_0,\ldots,A_r\}$. The cube can be chosen inside the common
intersection of the translated density balls.

Introduce independent Bernoulli selectors for this mixture. With
probability $1-O(e^{-c M})$, at least $cM$ groups contribute the product
law. Conditional on the revealed data, selectors and residual outcomes,
these summands are independent copies. Their sum translated by
$(v,k)\in\mathbb R^d\times\mathbb Z^r$ changes total variation by at most
$C(\|v\|+\|k\|)/\sqrt M$. Indeed each continuous marginal is a sum of
uniforms with unimodal density of supremum $O(M^{-1/2})$ by the
Fourier integral of a power of the sinc function. Each lattice basis
shift $A_j-A_{j-1}$ costs the same order: condition on the outcomes
outside those two neighboring types; within the pair the count is
a fair binomial, whose translate by one differs by at most its maximum
point probability. The number of retained trials is at least $c'M$
except with exponentially small probability. The basis is unimodular
so every integer shift follows by composition.

Add independent centered jitter, uniform on $[-1/2,1/2]^r$, in the count directions only. A
fractional shift between zero and one along one of these directions
costs the fractional part times the unit shift cost, by integration of
the constant densities on adjacent cells. Thus after centering and
dividing by $\sqrt M$ the jittered law has translation cost
$C\|v\|+O(e^{-cM})$ for all real shifts $v$. The matching Gaussian
has cost $C\|v\|$ by the covariance theorem, §6.

Finally, the [direct smooth comparison](DIRECT-D3.md), Proposition (A), gives error $O_K(M^{-1/2})$ for the centered and scaled reduced vector against its matching Gaussian. Jitter
adds $O(M^{-1/2})$ for uniformly Lipschitz tests. Convolve the two laws
with a smooth probability bump at scale $M^{-1/16}$. The translation
bounds cost $O(M^{-1/16})$, and testing the smoothed laws on an arbitrary
Borel set uses derivatives at most $C M^{3/16}$, hence gives a smaller
error. Undo centering and scaling and apply $R_*$, which removes the
jitter almost surely. This proves (13).

For prior uses of local smoothing, see [Cong and Xia, Lemma 4.1](https://doi.org/10.1017/apr.2023.15) for continuously distributed geometric statistics and [Barbour, Luczak and Xia](https://arxiv.org/abs/1807.06715) for integer-valued vectors. The claim here combines the two coordinate types in the stated smooth Poisson hull model, not a fixed-count approximation or an optimal rate.
