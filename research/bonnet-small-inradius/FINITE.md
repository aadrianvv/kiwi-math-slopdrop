# A finite-plane reduction for small-size conditioning

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

Use the stationary typical-cell model of [the main proof](PROOF.md),
in dimension $d\ge2$ and with any even spanning directional probability
$\varphi$. Let $F=f(Z)$ be the number of facets. Write $S$ for a
translation-invariant, increasing, continuous, degree-one homogeneous
size with $S(B)>0$, allowing $S=\Sigma^{1/k}$ for degree $k>0$.
Here $B$ is the unit ball. Set $E_a=\{S(Z)<a\}$.

**Theorem.** There exist constants $\delta_d>0$ and $C_d<\infty$
depending on dimension alone such that for $d+1\le k\le2d$,
$$
 \mathbb E[e^{\delta_d F}\mathbf1_{E_a,\ F\ge k}]
         \ \le\ C_d\sum_{q=k}^{2d}\Pr(E_a,\ F=q)                    \tag{1}
$$
for every $a>0$, intensity $\gamma>0$ and such $S,\varphi$.
In particular there is a uniform exponential moment under small-size
conditioning, also when further conditioned to be nonminimal if
that event has positive probability. This reduces
[Bonnet's Q1 and its rate question](https://arxiv.org/pdf/1702.01964#page=2)
to finitely many integrals up to dimension-dependent factors, not
to a structural classification for every size.

## 1. Cell intensity and subset selection

Write $\lambda_\gamma$ for the cell intensity, $P$ for the cell
containing the origin, $|K|$ for volume, and
$\mu(d(u,h))=\varphi(du)\,dh$ for $h>0$. For any nonnegative
translation-invariant cell functional $g$,
$$
 \lambda_\gamma \mathbb E[g(Z)]=\mathbb E[g(P)/|P|].                \tag{2}
$$
Indeed sum $g(K)\mathbf1_{\{0\in K\}}/|K|$ over the mosaic cells
and apply the stationary intensity formula. Integration of the
indicator over translations gives exactly $|K|$; origin ties are
null. In particular one must **not** discard the inverse volume
in working with the zero cell.

For a list of $q$ planes let $Q$ be the intersection of their
origin-side halfspaces. Let $\mathcal D_q$ denote boundedness with
$q$ distinct facets supplied by those planes. By (2) and Mecke,
$$
 I_q(a;\gamma):=\frac{\gamma^q}{q!}\int
  \mathbf1_{\mathcal D_q,\ S(Q)<a}
        \frac{e^{-\gamma\Phi(Q)}}{|Q|}\,d\mu^q
       =\lambda_\gamma\Pr(E_a,F=q).                                  \tag{3}
$$
This uses the unique set of active planes of the zero cell and the
absence of other planes meeting its interior. Here
$\Phi(Q)=\int h_Q\,d\varphi$ is the measure of planes hitting $Q$.
For arbitrary translates this still holds by evenness.

We use a standard quantitative Steinitz consequence (see e.g.
[Ivanov–Naszódi](https://arxiv.org/abs/2212.04308)): from the
facet halfspaces of every bounded full-dimensional polytope $P$
one can retain at most $2d$ whose intersection $Q$ satisfies
$$
                  P\subset Q\subset z+D_d(P-z)                     \tag{4}
$$
for some $z\in P$, with a dimension-only $D_d\ge1$.
Here are elementary details for the nonexplicit constants needed.
Normalize $P$ affinely so that a maximum-volume inscribed simplex
becomes a fixed regular simplex of inradius one centered at zero.
By maximality, replacing any one vertex by any point of $P$ shows
all barycentric coordinates have absolute value at most one.
Thus $B\subset P\subset L_d B$ in these coordinates. The normalized
facet vectors (right hand sides one) lie in $B$ and their convex
hull contains $L_d^{-1}B$. There is a uniform $\epsilon_d>0$ such
that at most $2d$ of them have convex hull containing
$\epsilon_d B$. Otherwise take a Hausdorff limit of a sequence of
counterexamples in the compact hyperspace of nonempty closed subsets
of $B$. The limit still has convex hull containing $L_d^{-1}B$;
by the ordinary Steinitz theorem at most $2d$ limit points already
contain the origin in the interior of their convex hull. Approximating these points
contradicts the assumed vanishing of the best radius. For the ordinary
theorem, take a minimally positively dependent set of nonzero vectors
of rank $j$ (so of size $j+1$) and recursively positively span the
quotient by its span using at most $2(d-j)$ more vectors. The polar
bound now gives (4), with $z$ the inverse image of zero.

If $P$ has at least $k$ facets, pad this retained set if necessary
by further original facets so its size $q$ lies in $[k,2d]$.
Every retained plane is still active by the strict witness on its
original facet, and (4) still holds. **We do not condition on a
chosen set being selected.** We bound from above by the sum over
all candidate subsets of sizes $k,\ldots,2d$; at least one
contributes the required majorant. Thus selection bias cannot
change the Poisson law used in applying Mecke below.

## 2. The empty copy and the remaining planes

Put $\alpha=1/D_d$, $\tau=\alpha/2$. If (4) holds, $P$ contains
$(1-\alpha)z+\alpha Q$. For fixed $Q$ a dimension-bounded finite
family of translates of $\tau Q$ suffices so that one is inside
any such copy. Indeed normalize $Q$ affinely as above, so
$B\subset Q\subset L_d B$. Then $(1-\alpha)z$ lies in $L_dB$.
Take an $\alpha/4$-net there of dimension-bounded cardinality.
If its point $y$ is within $\alpha/4$ of $(1-\alpha)z$, then
$$
                 y+\tau Q\subset (1-\alpha)z+\alpha Q
$$
by convexity and $B\subset Q$. Undo the normalization. The argument
is uniform in $Q$; one can break ties in the maximal simplex
lexicographically among vertex tuples for measurability.

For a fixed candidate tuple in Mecke's formula the remaining planes
form a fresh process. Let $M_Q$ count those meeting $Q$. For a tuple
actually satisfying (4), the number of other active planes is at
most $M_Q$ and at least one of the finitely many candidate copies
$Q_j$ just constructed has no other plane meeting its interior.
Putting $e^{\delta_d}-1=\tau/2$ and $\theta=\tau/2$, disjoint Poisson
increments give
$$
 \begin{aligned}
 \mathbb E\left[e^{\delta_d M_Q}
       \mathbf1_{\{\exists j:\ \text{no remaining plane hits }
                             \operatorname{int} Q_j\}}\right]
 &\le\sum_j e^{-\gamma\tau\Phi(Q)}
                   e^{\gamma(e^{\delta_d}-1)\Phi(Q)}\\
 &\le C'_d e^{-\theta\gamma\Phi(Q)}.                                 \tag{5}
 \end{aligned}
$$
Indeed the forbidden set has plane measure $\tau\Phi(Q)$ by
translation invariance and scaling. The allowed planes hitting $Q$
have measure at most $\Phi(Q)$. The bound makes no assumption
that the original unknown $z$ is independent of the planes.

Also $|P|^{-1}\le D_d^d|Q|^{-1}$ and $S(Q)\le D_d S(P)$ by (4).
Apply (2), use the nonnegative overcount in §1, then (5) for
each candidate. Absorbing the at most $2d$ chosen factors
$e^{\delta_d}$ into a dimension constant gives
$$
 \lambda_\gamma\mathbb E[e^{\delta_d F}\mathbf1_{E_a,F\ge k}]
    \le C''_d \sum_{q=k}^{2d}
         \theta^{-q} I_q(D_d a;\theta\gamma).
$$
The typical cell at intensity $\theta\gamma$ is the one at
$\gamma$ dilated by $1/\theta$ in distribution, and
$\lambda_{\theta\gamma}=\theta^d\lambda_\gamma$.
Since $\theta D_d=1/4$, (3) proves (1).

## 3. Consequences

The argument by positive spanning lists in §4 of the main proof
gives $n_{\min}\le2d$, with equality only for $d$ independent
lines (then every cell has $2d$ facets). In the other cases,
write $m=n_{\min}<2d$. By (1) and (3),
$$
 \Pr(F>m\mid E_a)
     \ \asymp_d\
   \frac{\sum_{q=m+1}^{2d}I_q(a;\gamma)}
        {\sum_{q=m}^{2d}I_q(a;\gamma)}.                              \tag{6}
$$
This is an iff test for convergence to zero using at most $2d$
planes, even if the failed configurations have unbounded facet
count. Applying (1) with $k=d+1$ or $k=m+1$ gives the asserted
conditional exponential moments.

A separate structural observation applies whenever the first-order
probability on the inradius scale is positive, in particular if
$m=d+1$. Use the selected tangent polyhedron $T$, the number $J$
and the limiting shape $Y$ in §§2–3 of the main proof. Define
$$
 S_\infty(T)=\lim_{L\to\infty} S(T\cap LB),\qquad
 w=1/S_\infty(T),\qquad 1/\infty=0 .
$$
The limit exists by inclusion. For any bounded continuous function
$g$ of the count and the normalized shape (allowing lower-dimensional
limits),
$$
 \frac{\mathbb E[g(F,Z/\Phi(Z))\mathbf1_{E_a}]}{\gamma a}
       \longrightarrow \mathbb E[w\,g(d+1+J,Y)].                     \tag{7}
$$
Indeed couple the residual process as in that proof, writing
$r=az$. Only $0<z<1/S(B)$ matters. For each fixed $z>0$ the body
divided by $r$ is eventually $T\cap(r^{-1}Z_0^\circ)$, increasing
to $T$ as $a$ decreases, where the fresh zero cell contains a
positive ball and is bounded. Its size tends to $S_\infty(T)$ by
sandwiching between the ball truncations. Thus the size indicator
tends almost everywhere in $z$ to $\mathbf1_{\{z<w\}}$. Integrate
against $e^{-\gamma az}\,dz$ and apply dominated convergence with the
count and shape limits in the main proof.

If $\mathbb E w>0$ this gives the conditional limit by normalization.
When $m=d+1$ positive probability of simplex cells forces positive
probability of a bounded tangent simplex: a full-dimensional simplex
has affinely independent positively spanning facet normals after
normalization, all tangent to its unique inball. Thus $\mathbb E w>0$,
and Q1 is affirmative exactly when $S_\infty(T)=\infty$ on almost
every unbounded tangent polyhedron. Formula (7) by itself does not
resolve the cases with $\mathbb E w=0$.
