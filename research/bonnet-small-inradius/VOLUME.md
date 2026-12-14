# Small volume for arbitrary directional laws: a circuit formula

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

## 1. The result

Consider [Bonnet's Q1 and Q2](https://arxiv.org/pdf/1702.01964#page=2)
with size equal to ordinary $d$-dimensional **volume**. Use the
[stationary Poisson hyperplane model](PROOF.md) in $\mathbb R^d$,
$d\ge2$, with intensity $\gamma>0$ and arbitrary even probability
$\varphi$ on $S^{d-1}$ with spanning support. Let $Z$ be the
**typical** cell, $F$ its facet count and $n_{\min}$ the least
count of positive probability. Write $|K|$ for volume. A circuit is
a minimally linearly dependent list of vectors; its rank is one
less than its size. In particular two collinear samples make a
rank-one circuit.

Define the following integers using independent draws from $\varphi$.

* $M$ is the largest $j$ such that $j+1$ draws form a circuit of
  rank $j$ with positive probability.
* $s$ is the largest $k$ such that $k$ groups of $M+1$ draws
  each form rank-$M$ circuits and their spans are in direct sum,
  with positive joint probability.

These parameters refer to **positive probability**, not merely to
points in the topological support. They exist: $d+1$ draws always
include some circuit. We have $1\le M\le d$, $1\le s\le d/M$. Set
$$
          \ell=d-sM,\qquad q_* = s(M+1)+2\ell .
$$

**Theorem.** As $v=\gamma^d a\downarrow0$, for a constant
$0<c_\varphi<\infty$,
$$
     \Pr(|Z|<a)\ \sim\
        c_\varphi\,v^{1/M}\big(\log(1/v)\big)^{s-1}.                 \tag{1}
$$
The conditional law of $F$ given $|Z|<a$ converges in total
variation, and its limit assigns positive mass to $q_*$. Furthermore
$$
 \boxed{\quad
    \Pr(F=n_{\min}\mid |Z|<a)\longrightarrow1
                \quad\Longleftrightarrow\quad n_{\min}=q_* .
 \quad}                                                             \tag{2}
$$

There is joint weak convergence with the shape, allowing
lower-dimensional limits. Specifically, normalize by
$$
 \widehat K=\frac{K-b(K)}{\Phi(K)},\qquad
 b(K)=\frac{d}{\sigma(S^{d-1})}\int_{S^{d-1}}u h_K(u)\,\sigma(du),
 \qquad \Phi(K)=\int h_K\,d\varphi,
$$
where $\sigma$ is ordinary surface area. The chosen center is
continuous, translation equivariant and homogeneous. We use
Hausdorff distance. If $\ell>0$ the limit shape has dimension
$\ell$ almost surely. If $\ell=0$, it is a simplex of dimension
$M$ almost surely. The proof specifies the limiting distribution
by integrals in §5.

**Prior scope.** [Bonnet's Theorem 3.1](https://arxiv.org/pdf/1702.01964#page=8)
assumes $\Sigma^{1/k}\ge c\Phi$ on all bodies, which fails for
volume by taking thin bodies around a segment. His Theorem 4.1
and [Schneider's Theorem 2](https://arxiv.org/pdf/1808.05432)
already cover simplex limits for absolutely continuous and
subspace-free laws, respectively. For $d=2$ and two lines of
directions the segment limit under area conditioning is known from
[Beermann, Redenbach and Thäle](https://arxiv.org/abs/1211.5488).
The point here is the arbitrary-law volume asymptotic and
classification, including singular laws not covered by the
simplex regime.

## 2. The offset integral and the only circuits that can matter

Scale to intensity one and threshold $v$. Write $\lambda$ for
the cell intensity. Fix $q\ge d+1$ and $q$ independent unit normals
$u_1,\ldots,u_q$. For almost every tuple, none of its circuits have
rank greater than $M$, and no more than $s$ disjoint rank-$M$
circuits have direct-sum spans. This follows from the definitions
by a finite union over index choices. Also all normals lie in the
support. We will work on this full-measure set without any angular
separation assumption.

The underlying integral is (3) of the [finite-plane reduction](FINITE.md),
which contains the inverse-volume correction from zero to typical
cell. Here is its useful signed-offset version. For any choice of
$d$ linearly independent rows, relabeled first, let $B$ be their
matrix and $D=|\det B|\in(0,1]$. Write $u_i=\sum_{j=1}^d b_{ij}u_j$
for $i>d$. In the original positive offsets set
$$
       h_j=\langle u_j,z_0\rangle\quad(j\le d),\qquad
       h_i=\langle u_i,z_0\rangle+t_i\quad(i>d).
$$
The Jacobian is $D$. Up to translation by $z_0$, the resulting
polytope is
$$
 P(t)=\{x:\langle u_j,x\rangle\le0\ (j\le d),\
              \langle u_i,x\rangle\le t_i\ (i>d)\}.
$$
The offsets $t_i$ are signed. Positivity of all original offsets
is equivalent to $-z_0\in\operatorname{int} P(t)$ on the active
full-dimensional configurations, so integration in $z_0$ cancels
the inverse volume exactly.

Thus for any translation-invariant restriction on the configurations,
the contribution to $\lambda\Pr(F=q,|Z|<v)$ is
$$
 \frac1{q!}\int d\varphi^q(U)\ D
 \int_{\mathbb R^{q-d}}
   \mathbf1_{\mathcal A,\ |P(t)|<v}\ e^{-\Phi(P(t))}\,dt,             \tag{3}
$$
where $\mathcal A$ demands that $P(t)$ is bounded, full-dimensional,
with all $q$ distinct facets active, and includes that restriction.
One can insert bounded continuous tests of $\widehat P(t)$.
When the basis depends on the polytope, partition the original
integral first by the choice of basis and then use (3) separately.
Keep the original labels for tie breaking. We now describe a
finite partition which controls even nearly dependent bases.

## 3. An angular estimate with its Jacobian paid

Let $z$ be the average of all vertices of the polytope and $h'_i$
its positive supports measured from $z$ at the facet normals.
Choose a basis maximizing the absolute determinant of the **scaled**
rows $u_j/h'_j$, with fixed tie breaking. In these coordinates
$$
                 |b_{ij}|\,h'_j/h'_i\le1
$$
by replacing a row. Thus
$$
     |P|\ge (2/d)^d D^{-1}\prod_{j=1}^d h'_j,                        \tag{4}
$$
by including the box $|\langle u_j,x-z\rangle|\le h'_j/d$.

For each basis row $j$ choose an extra row $i=i(j)>d$ with
$$
              b_{ij} h'_j/h'_i < -1/(L+1),\qquad L=\binom qd ,
                                                                         \tag{5}
$$
breaking ties by first index. Such a row exists. The normalized
coordinate $\langle u_j,x-z\rangle/h'_j$ is at most one and has
mean zero over the at most $L$ vertices, hence is everywhere
at least $-(L-1)$. The point with this coordinate $-(L+1)$ and
all others zero must violate an extra row.

Let $m_i$ be the number of coordinates assigned to row $i$ and
$S_i=\{j:b_{ij}\ne0\}$. Row $i$ and the basis rows in $S_i$
form a circuit, so
$$
 m_i\le |S_i|\le M,\qquad \sum_{i>d}m_i=d .
$$
Call a row with $m_i=M$ full. Its support consists of precisely
the assigned coordinates, and all its coefficients there are
negative. It thus makes a **positive** circuit of rank $M$.
Different full rows have disjoint supports in the basis and hence
their circuit spans are in direct sum. There are at most $s$
full rows.

For each $j$ let $d_j$ be the distance of $u_j$ to the span of the
other basis vectors indexed by $S_{i(j)}$. Projecting the unit
vector $u_{i(j)}$ orthogonally off that span gives
$|b_{i(j),j}|d_j\le1$. In addition,
$$
  |t_i|=\left|h'_i-\sum_j b_{ij}h'_j\right|\le(d+1)h'_i .
$$
So (5) yields $h'_j\ge c_{d,q} d_j |t_{i(j)}|$.
The following estimate prevents an inverse determinant singularity:
$$
                          \prod_j d_j\ \ge\ D^M.                    \tag{6}
$$
Indeed run Gram–Schmidt in a uniformly random permutation of the
basis. The factor at row $j$ is at most one, and is at most $d_j$
if $j$ comes last among $S_{i(j)}$, which occurs with probability
$1/|S_{i(j)}|\ge1/M$. Summing expected logarithms gives
$\log D\le M^{-1}\sum_j\log d_j$.

Combining (4)–(6), on this part of the integral
$$
 |P(t)|\ge c_{d,q} D^{M-1}\prod_{i>d}|t_i|^{m_i},\qquad
 e^{-\Phi(P(t))}\le e^{-c\sum_{i>d}|t_i|}.                           \tag{7}
$$
For the second bound $|t_i|\le(d+1)\operatorname{diam}P$, and
by evenness and spanning, $\Phi(P)$ controls diameter by a positive
law-dependent constant: apply it to a diameter segment and minimize
over the unit sphere. The constants in (7) are independent of the
sampled directions, though $c$ may depend on $\varphi,d,q$.

## 4. Dominance and the logarithmic power

Set $x=v^{1/M}$, $L_x=\log(1/x)$ and $\beta=(M-1)/M$.
Write $k$ for the number of full rows. For each fixed basis and
assignment, (7) restricts the contributing offsets in (3) to
$$
       A(\xi)\prod_{i\ {\rm full}} t_i
               \le C x D^{-\beta},\qquad
       A(\xi)=\prod_{i\ {\rm not\ full},\ i>d}|\xi_i|^{m_i/M},       \tag{8}
$$
where $\xi$ denotes all the nonfull extra offsets.
Each full $t_i$ is positive because its coefficients are negative
on its support. Empty products are one. Crucially
$$
    \int e^{-c\|\xi\|_1} A(\xi)^{-1}
                    (1+\log^+ A(\xi))^d\,d\xi<\infty               \tag{9}
$$
since every exponent in $A$ is strictly less than one.

Separate the full offsets into those in $(0,1)$ and those at least
one. For an upper bound the latter can be dropped from (8) and
integrated with the exponential in (7). For $h\ge1$ coordinates in
$(0,1)$ the volume under product threshold $z\le1$ is
$$
                  z\sum_{j=0}^{h-1}\frac{(\log(1/z))^j}{j!},
$$
by taking negative logarithms; for $z>1$ use one. Substitute
$z=CxD^{-\beta}/A(\xi)$ and use (9). **Including the Jacobian $D$**,
this bounds the contribution for each tuple by
$$
                 C' D^{1/M} x(1+L_x)^{h-1}.                         \tag{10}
$$
In fact $\log^+(1/z)\le L_x+\log^+ A+O(1)$ because $D\le1$.
For $h=0$, bound the indicator of $A\le CxD^{-\beta}$ by
$CxD^{-\beta}/A$. This gives $O(D^{1/M}x)$ and in fact $o(x)$
after integration, by dominated convergence upon dividing by $x$:
for each tuple with $D>0$ and almost every $\xi$, $A>0$.

These estimates require **no inverse angular moments** and apply
to singular and atomic distributions. They show that after division
by $xL_x^{s-1}$ all pieces tend to zero unless $k=h=s$. In particular
lower-rank circuits cannot generate the missing logarithms. This is
a bound for each fixed $q$; summation over unbounded $q$ will use a
different argument.

## 5. Existence of the leading limit

Consider a remaining part with all $s$ full offsets in $(0,1)$.
Write
$$
     -\log t_i=(L_x+z')p_i,\qquad
           p_i>0,\quad\sum_{i\ {\rm full}}p_i=1,\qquad z'>-L_x .
$$
Use Lebesgue measure $dp$ in the first $s-1$ simplex coordinates
(point mass one for $s=1$). The full-offset volume element is
$x e^{-z'}(L_x+z')^{s-1}\,dz'\,dp$. Thus the limiting integral
for (3) divided by $xL_x^{s-1}$ is obtained by taking the pointwise
limit of
$$
 \frac{D}{q!}\,e^{-z'}(1+z'/L_x)^{s-1}
   \mathbf1_{\{z'>-L_x\}}\mathbf1_{\mathcal A,\ |P(t)|<x^M}
       e^{-\Phi(P(t))}                                               \tag{11}
$$
against $d\varphi^q(U)\,d\xi\,dz'\,dp$, and summing over the
finitely many basis and assignment choices.
Here $\mathcal A$ includes both choices.
For domination when $L_x\ge1$, omit the indicated power in favor
of $(1+(z')_+)^{s-1}$, use $e^{-c\|\xi\|_1}$ from (7), and impose
the necessary lower bound from (8),
$$
                  z'\ge\log A(\xi)+\beta\log D-\log C .
$$
Integrating this majorant in $z'$ costs at most a constant times
$e^{-c\|\xi\|_1}(D+D^{1/M}/A(\xi))$, integrable by (9).

Here are details of pointwise convergence, including ties in the
basis choice. For fixed normals, every candidate vertex is obtained
from a nonsingular $d$-row subsystem and is linear in the offsets.
Feasibility, equality of candidate vertices, incidence, dimensions
and distinct activity are determined by finitely many polynomial
sign tests. Boundedness depends only on the recession cone from
the normals. With a fixed face list one can compute volume by
barycentric subdivision into simplices, hence by finitely many
determinants and signs. The vertex average, comparisons for choosing
the basis, and (5) also have polynomial tests after clearing
positive denominators. Along the substitution in this section,
each tested polynomial in the offsets and $x^M$ becomes a finite
linear combination of real exponentials in $L_x$. It is either
identically zero or has a fixed eventual sign, regardless of
coincidences of exponents. Thus the indicators in (11) have limits.
When active eventually, the same finite vertex list converges as
the full offsets vanish, so the content converges. This proves
existence of the limits for fixed $q$.

For the shape assertion use coordinates
$y_j=-\langle u_j,x_{\rm point}\rangle$ for a point in $P(t)$.
The constraints on the full blocks are exactly
$$
 y_j\ge0,\qquad
        \sum_{j\in S_i}|b_{ij}|y_j\le t_i\quad (i\ {\rm full}).
                                                                        \tag{12}
$$
Thus those $sM$ coordinates shrink to zero. Write $y_R$ for the
remaining $\ell$ coordinates. If $\ell>0$, the limiting residual
inequalities are
$$
                y_R\ge0,\qquad H y_R\le\xi,
             \qquad H_{ij}=-b_{ij}\quad (i\ {\rm nonfull},\ j\in R).
                                                                        \tag{13}
$$
The recession cone is trivial whenever the original configuration
is bounded, since a residual recession direction lifts by zeros
on the full blocks. The residual set is nonempty for an eventually
active configuration by vertex convergence. For almost every
$\xi$ it then has interior in dimension $\ell$: the feasibility
cone $H\mathbb R_+^\ell+\mathbb R_+^{q-d-s}$ is polyhedral and
full-dimensional in the offset space. Away from its null boundary,
feasibility persists on decreasing all offsets slightly, and one
can then perturb $y_R$ to be strictly positive. The entire set
(13) embeds with all block coordinates zero for every positive
choice of $t_i$. Conversely every limiting point satisfies (13).
Thus the limit has dimension $\ell$ and positive content.

If $\ell=0$, all extra inequalities other than (12) become impossible
or redundant for almost every $\xi$ (each nonzero right hand side
dominates the vanishing left hand side). Only the product of the
$s$ simplices can contribute. For almost every $p$ there is a unique
smallest $p_i$, hence a unique largest scale $t_i$ relative to
which all other blocks shrink to zero. The normalized limit is a
simplex of dimension $M$, since the fixed coordinate map is
invertible and the shape normalization removes scale.

This also proves convergence in (11) with any bounded continuous
test of $\widehat P(t)$ inserted. To obtain the joint limit law,
sum these limiting measures over $q$ and normalize by their total
mass; finiteness, positivity and the exchange of sum and limit
are justified next.

## 6. Positive mass at the claimed count

By definition one can draw $s$ direct-sum rank-$M$ circuits with
positive probability. By evenness one can make them all positive
circuits with positive probability (use independent signs). Omit
one normal per circuit to begin a basis. Complete the basis with
$\ell$ further samples independent modulo their span, an event of
positive conditional probability by spanning. Take $\ell$ more
normals sufficiently close to the negatives of these last basis
vectors, again with positive conditional probability because the
drawn vectors lie in the symmetric support. The total number is
$q_*$. This construction includes $\ell=0$.

For a lower bound use (3) with this designated basis, **without
requiring it to be selected** by §3. The $s$ omitted circuit
normals give precisely (12). For the last $\ell$ extras take
$\xi_i\in[1,2]$. In the fixed basis their inequalities are close
to upper coordinate bounds on $y_R$. With sufficiently good
directional approximations and $0<t_i<\epsilon$ for a sufficiently
small constant, the residual sections are uniformly bounded,
full-dimensional and have all $2\ell$ residual facets active.
Indeed the coefficient matrix on the residual coordinates is
close to the identity and the block contributions are uniformly
small. The largest coordinate is bounded using its own inequality;
strict witnesses for each upper and lower facet of the box
persist by varying that coordinate slightly. Each block facet
also has a witness with all the other inequalities strict by using
interior points in the other blocks and a fixed small positive
residual vector. Thus $P(t)$ is active with $q_*$ facets, bounded
content, and
$$
                         |P(t)|\le C(U)\prod_{i=1}^s t_i^M .
$$
Constants here may depend on the fixed directions. Integrate over
the positive $t_i<\epsilon$ with product below a sufficiently
small multiple of $x$. The product formula from §4 gives a positive
lower limit after division by $xL_x^{s-1}$. Fatou over the
positive-measure direction event proves that the limiting mass at
$q_*$ is strictly positive.

For each $d+1\le q\le2d$, §§4–5 give an $O(xL_x^{s-1})$ upper bound.
The [finite-plane exponential moment estimate (1)](FINITE.md)
applied to $S(K)=|K|^{1/d}$, threshold $v^{1/d}$ and $k=d+1$,
therefore bounds the sum of masses at $q>Q$ by
$O(e^{-\delta_d Q}xL_x^{s-1})$, uniformly as $x\downarrow0$.
The same bound controls the tails for bounded tests. This proves
the exchange of sum and limit, the joint convergence and total
variation convergence of the discrete marginal. It proves (1)
since $L_x=M^{-1}\log(1/v)$ and the cell intensity is fixed
and positive. In particular $n_{\min}\le q_*$.

## 7. When is the limiting count minimal?

If $n_{\min}<q_*$, the positive limiting mass at $q_*$ proves
failure of minimality. Suppose then $n_{\min}=q_*$. For any
contributing full blocks in §5 let $W$ be the span of their
normals. If $\ell>0$, the nonzero projections of the support onto
$W^\perp$ must occupy exactly $\ell$ independent lines. Indeed
otherwise a basis of projected support directions plus a direction
outside those lines yields, by using both signs, a positive circuit
of rank at least two. Complementing it by opposite basis pairs
gives a positive spanning list in the quotient of size at most
$2\ell-1$. Lift this list and add the $s$ positive circuits spanning
$W$. Together they span positively in the whole space, with at most
$q_*-1$ vectors. As shown in §4 of the main proof, prescribing
planes near such a support list gives $n_{\min}\le q_*-1$, a
contradiction.

Consequently each residual row in (13) is either zero or parallel
to a coordinate functional: the residual basis already provides
one direction per projected line. A zero projected row cannot
remain active for almost every $\xi$. Among rows on the same
oriented ray, including the basis bounds $y_j\ge0$, at most one
can remain active. Indeed after rescaling positive multiples to
the same left hand side their offsets are distinct for almost
every $\xi$; the contributions from the full blocks tend to zero
uniformly on (12), so the looser inequalities eventually cannot
give facets. Thus there are at most $2\ell$ residual facets and
at most $q_*$ in all. The same conclusion for $\ell=0$ was proved
in §5. No larger count has limiting mass, proving (2).

## 8. Checks

* Subspace-free laws have $M=d,s=1,\ell=0$, recovering the
  $v^{1/d}$ scale and the simplex limit.
* Independent lines give $M=1,s=d$, hence $v\log^{d-1}(1/v)$
  up to a positive constant, as for a product of independent
  exponentials with a fixed linear change of coordinates.
* A direct product of two diffuse planar mosaics has $M=2,s=2$,
  with a logarithmic factor and a two-dimensional simplex limit.
* A direct product of a subspace-free three-dimensional mosaic
  and a diffuse planar mosaic has $M=3,s=1,\ell=2$.
  Here $n_{\min}=4+3=7$ but $q_*=4+4=8$, so volume conditioning
  does **not** force minimality. Indeed direct-product cells have
  additive facet counts and each factor can realize its minimum.
  Thus the classification is not simply an assertion that all
  volume-small cells minimize their facet count.
