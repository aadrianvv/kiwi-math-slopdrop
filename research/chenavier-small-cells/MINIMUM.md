# Second-order law of the minimum volume

Companion to [the volume proof](PROOF.md) and
[the signed typical-cell correction](CORRECTION.md), 14 December 2026.
Research draft, not peer reviewed.

Use the notation of those two proofs, including $d\ge3$,
$m=d+1$, $p=d-1$, $q=1+2/p$, and
$\ell(v)=\log(1/v)$ for $d=3$, $1$ otherwise. Put
$\eta(v)=v^{q-1}\ell(v)$, equivalent to $g(v)$ near zero.
Let $b=\rho^{-1/m}$ for an observation window of volume $\rho$.
Then at every fixed $u>0$,
$$
 \Pr(A_\rho>bu)
 =e^{-c_d u^m}\left(1-b_d u^{d+q}\eta(b)+o(\eta(b))\right),           \tag{1}
$$
with the **same positive** $b_d$ as for the Palm volume.
In particular clustering does not affect the first correction. To see
this one needs a smaller dependence error than the $O(g(b))$ bound
against the limiting Poisson process in the main proof.

## 1. Pairs with interacting neighborhoods

For a site $x$ let $V_x$ and $h_x$ denote its cell's volume and radius
from its nucleus. In the unit-intensity Palm configuration with a site
at zero, we claim
$$
 \mathbb E^0\sum_{z\ne0}
 {\bf1}\{V_0,V_z\le v,\ h_z\le h_0,\ |z|\le4h_0\}
                  =o(v^m\eta(v)).                                  \tag{2}
$$
We use the coordinates of §§2–4 of the correction proof. Insert the
nearest $d$ sites in radial order, divide lengths by $L$, and keep
their positions $\delta A_i U_i$ fixed. Both volume cutoffs are now
$\delta^p$. Let $Y_h$ be a fresh Poisson process of intensity $h=L^d$
in the ball of radius six, not two, in divided coordinates. Use $F_\delta$
for the earlier nearest-site and volume test at zero. When it succeeds
the radius at zero in divided coordinates is at most one. Let
$T_\delta$ be zero on failure, and on success the number of other
centers satisfying the rescaled remaining tests in (2). Test the fixed
sites as well as points of $Y_h$. The ball of radius six suffices:
any counted center is within four, and its radius is at most one, so
all its active sites are in the ball. Conversely a counted cell in the
restricted configuration cannot be affected by outside points.

With $\omega$ and the necessary ball $E$ from §3 of the correction,
$$
          \mathbb E T_\delta\le C\omega\min(h^2,h).                   \tag{3}
$$
Indeed two bounded cells among finitely many sites require at least
$d+3$ sites since both nuclei are interior to the convex hull. Thus at
least two additional points are necessary, including one in $E$.
For $h\le1$ use $T_\delta\le d+\#Y_h$ and the Poisson series. For
$h\ge1$ the fixed sites and points of $E$ contribute at most $C h\omega$
by the necessary-point condition. For a counted point $z\notin E$ of
$Y_h$, insert it and a further point of $E$. The cell at zero must
reach distance $|z|/4$, hence also after both inserted points and the
fixed sites are removed. The empty-ball estimate in the main proof
still applies inside the ball of radius six. The remaining contribution
is at most
$$
 C h^2 |E|\int_{|z|\le4} e^{-c h |z|^d}\,dz\le C' h\omega .
$$

For almost every fixed finite list of additional sites, $T_\delta\to0$
as $\delta\to0$. In fact failure of positive transverse span forces
failure at zero as shown in §4 of the correction. Under positive
transverse span, the limiting vectors $A_i u_i$ in the hyperplane
$H$ form a simplex with zero in its relative interior. Each is an
exposed vertex even after including zero. Consequently each fixed
site other than the origin has a cell containing a ball of radius
bounded below independently of small $\delta$, in the coordinates
divided by $L$. To check this choose a unit vector strictly exposing
its vertex among the $A_i u_i$ and zero. Around a sufficiently small
positive multiple of this vector take a fixed open ball where the
exposing inequalities stay strict and every additional site is farther
than zero. The comparisons with the other collapsing sites hold for
small $\delta$: expand the squared distances, divide their differences
by $\delta$, and use strictness on a smaller closed ball. Each
additional site also keeps a positive inradius since it stays away
from the collapsing cluster and the other additional sites. No such
volume tends to zero.

The insertion integral for (2) is therefore (3) of the correction proof
with $t=1$ and $D_\delta(L^d)$ replaced by $\mathbb E T_\delta$,
without any subtraction. For $d>3$ use (3) above and dominated
convergence exactly as in §5 there. For $d=3$ the portion $L\ge1$ is
$O(v^{d+2})$. On $L^d=v^r,\ 0<r<1$, the quotient
$\mathbb E T_\delta/h^2$ tends to zero: only the two-point term of
the finite-ball series can contribute in the limit, and this term
vanishes by the fixed-list argument. Higher terms are $O(h)$ after
division since $T_\delta\le d+\#Y_h$. Bound (3) permits integration,
and $r>1$ gives zero as in the correction proof. Since
$v^{d+q}\ell(v)=v^m\eta(v)$, this proves (2).

## 2. Comparison with the true mean

Take $v=bu$ with $u>0$ fixed. Retain only observed cells of volume
at most $v$ and radius at most $R=(K\log\rho)^{1/d}$ in the original
coordinates. The mean number of omitted small cells is $O(\rho^{-2})$
for a sufficiently large constant $K$, by (9) of the main proof.
Divide space into cubes of side $R$ and write $X_i$ for the retained
count in the portion of the observation window in cube $i$.
Each count is determined by sites within distance $2R$ of the cube.
Thus $X_i$ is independent of the entire collection outside a bounded
neighborhood $\mathcal N_i$ of cubes, for instance all indices at
supremum distance at most six from $i$ form such a neighborhood.
Include $i$ itself. Put $M_i=\sum_{j\in\mathcal N_i}X_j$.

For clarity, the total variation distance between the sum and a
Poisson variable with its actual mean is at most
$$
        2\sum_i \left(\mathbb E[X_i(M_i-1)]
                         +\mathbb E X_i\,\mathbb E M_i\right).       \tag{4}
$$
Indeed use the thinning interpolation of §5 of the main proof,
now for a count. In the thinning derivative for an atom from cube $i$,
remove the other atoms of its neighborhood from the argument of the
first difference of the indicator; this costs at most
$2\mathbb E[X_i(M_i-1)]$. In the Poisson derivative split the mean
as $\sum_i\mathbb E X_i$ and remove the whole neighborhood for the
$i$-th term, at cost at most $2\mathbb E X_i\,\mathbb E M_i$.
The remaining terms cancel by the stated independence.

The second sum in (4) is $O(\rho R^d v^{2m})$ by the Palm bound
and the bounded number of cubes per neighborhood. For the first sum,
pairs with center separation at most four times the larger radius
contribute $o(\rho v^m\eta(v))$ by (2), charging both orderings to
the larger cell **radius**. At fixed remaining pairs of locations $x,z$
under two-point insertion, the required radius bound for each cell
is now also less than $|x-z|/4$. This test together with its volume
cutoff is decided inside the ball of radius $|x-z|/2$ about that
center, as before by active-site localization. The two balls have
disjoint interiors and do not contain the opposite inserted site,
so the joint probability is at most $\Pr(V\le v)^2$. Integration over
neighboring cubes contributes $O(\rho R^d v^{2m})$ again.
Since $\rho R^d v^{2m}=O(\rho^{-1}\log\rho)=o(\eta(v))$, the Poisson
comparison error is $o(\eta(v))$. Restoring omitted cells and their
mean changes this by $O(\rho^{-2})$.

It follows that the void probability differs from
$\exp(-\rho\Pr(V\le v))$ by $o(\eta(v))$. Substitution of the
typical-cell expansion and $\ell(bu)/\ell(b)\to1$ give (1).
