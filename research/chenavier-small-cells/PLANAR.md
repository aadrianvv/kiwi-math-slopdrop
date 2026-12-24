# The planar facet integrals have an entire generating function

Companion to [the volume proof](PROOF.md), 14 December 2026.
Research draft, not peer reviewed.

For $d=2$, write $I_k=|G_k|$, where $G_k$ consists of the ordered
$k$-tuples $(z_1,\ldots,z_k)$ for which the half-planes
$2p\cdot z_i\le |z_i|^2$ define a bounded polygon $D$ of area at most
one with all $k$ sides effective. Using a strict cutoff instead gives
the same integral by dilation along rays in configuration space.
In the notation of [Chenavier, §4.1, Question 1](https://www-lmpa.univ-littoral.fr/~chenavier/these.pdf#page=112)
we prove
$$
                       I_k\le C^k/k!,\qquad k\ge3 .
$$
Thus each integral is finite and even the ordinary series $\sum I_k v^k$
has infinite radius of convergence. This statement does not assert that
the flower-weighted distribution is entire in $v$.

## 1. Thin-strip parameters

Write $z_i=2a_i u_i$, $a_i>0$ and $u_i$ a unit vector. Effectiveness
implies $a_i=h_D(u_i)=\max_{p\in D}p\cdot u_i$. Let
$H=\max_{p\in D}|p|$. First suppose $R\le H<2R$ with $R=2^j$, $j\ge0$.
Choose a unit vector $w$ with $Hw\in D$. The triangle formed by
$0,Hw,p$ shows $|p\cdot w^\perp|\le 2/R$ throughout $D$.

Approximate $w$ by a unit direction $e$ on a fixed net of $O(R^2)$
directions, to chord error at most $R^{-2}$. Then $|p\cdot e^\perp|
\le4/R$ on $D$. Round each $h_D(\pm e)$ upwards to a multiple $b_\pm$
of $1/R$. There are $O(R^2)$ choices for each endpoint, hence
$O(R^6)$ triples $(e,b_+,b_-)$ in all.

Two constraints have an additional localization. The points
$(R/2)w\pm(4/R)w^\perp$ are outside $D$, so for each sign some
constraint satisfies
$$
 H(u_i\cdot w)_+\le a_i<
 (R/2)(u_i\cdot w)\pm(4/R)(u_i\cdot w^\perp).
$$
The two indices are distinct because the signs of $u_i\cdot w^\perp$
are forced to be opposite. We have $|u_i\cdot w|\le8/R^2$ and
$a_i\le8/R$. In particular each of these sites satisfies
$|u_i\cdot e|\le9/R^2$ and $|z_i|\le16/R$. For fixed net data this
costs planar measure at most $C R^{-4}$ per site.

## 2. Ordering on the remaining support shell

In any of the four quadrants write
$u=\sigma e\cos\theta+\tau e^\perp\sin\theta$,
$\sigma,\tau\in\{-1,1\}$ and $0\le\theta\le\pi/2$.
For every effective site in the quadrant put
$$
 q=R(a-b_\sigma\cos\theta)+4\sin\theta.
$$
As $a=h_D(u)$, this is the value at $\theta$ of
$$
 \max_{p\in D}
 \{ R(\sigma p\cdot e-b_\sigma)\cos\theta+
                    (R\tau p\cdot e^\perp+4)\sin\theta\}.
$$
The coefficient of the cosine is nonpositive and the sine coefficient
is in $[0,8]$. A point maximizing $\sigma p\cdot e$ has cosine
coefficient at least $-1$. Thus this function is nondecreasing and takes
values in $[-1,8]$. For **fixed** net data the change of variables
from a site's polar coordinates satisfies
$dz=4a\,da\,d\theta\le8\,dq\,d\theta$, since $a\le2R$.

For $s$ labeled remaining sites split among quadrants with counts
$n_1,\ldots,n_4$, fix all angles. In each quadrant their $q$'s must
be sorted in the same order as the angles (ties are null). Therefore
the $q$-volume is at most
$9^s/\prod_j n_j!\le 36^s/s!$. Integrating the angles and summing over
the quadrant assignments costs only an additional constant to power $s$.
This bound concerns a superset of the allowable data; it need not
reconstruct a supporting polygon.

Use this estimate with $s=k-2$, allowing $k(k-1)$ choices of
the two localized labels. The contribution of the dyadic shell is at most
$$
 C R^6\, k(k-1)\,(C R^{-4})^2\,\frac{C^{k-2}}{(k-2)!}
 \ \le\ R^{-2}\frac{(C')^k}{k!}.
$$
For $H<1$ use a single fixed $e$, $R=1$ and $b_\pm=1$; the argument
of §2 applies to all $k$ sites, since the support in each axial
direction is in $[0,1]$. Summing the shells proves the claim.
