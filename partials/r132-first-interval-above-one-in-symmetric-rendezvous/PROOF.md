# The optimal deadline curve immediately above one

Use the symmetric complete-graph model of [the threshold note](../r122-symmetric-rendezvous-at-the-deadline/PROOF.md).
[Dani, Hayes, Moore and Russell, Theorem 3 and §5](https://arxiv.org/abs/1609.01582)
give the limiting failure probability up to $n$ visits and ask what
happens for $n<T<4n$.

**Proposed theorem.** For $0\le h\le 3\cdot10^{-4}$ set
$$
 A=\tfrac12(e^{-h}+(1-h)^2),\qquad K=e^{-1-h}.
$$
Then
$$
 \lim_{n\to\infty} F_n(\lfloor(1+h)n\rfloor)=\frac{AK}{A+K}.
$$
The interval is deliberately conservative. At $h=0$ the value is
$p=1/(e+1)$. The right derivative is $-p-p^2/2$, whereas playing
an optimal one-unit round followed by an independent optimal short
round with fresh private relabellings gives derivative $-p$ by
Dani et al., equation (11).

## Three roles

Write $s=T-n$ and partition the dates into two special blocks of $s$
dates each and $n-s$ ordinary dates. A player chooses to be a light
traveller with probability $K/(A+K)$. Such a player chooses one of
the special blocks with equal probabilities, visits $s$ distinct
nonhome sites there, and stays home at all other times. A heavy
traveller moves throughout. They visit $n-s$ distinct sites on the
ordinary dates, and tour the remaining $s$ sites in each special
block in independent uniform orders.

Different travel classes always meet. Two light travellers choosing
different blocks fail with limiting probability $(1-h)^2$ by exposure
of the home partners. For the same block the limit is $e^{-h}$ by
sparse permutation avoidance. Two heavy travellers fail with limiting
probability $K$. Indeed, at most two tested pairs use each letter on
either side, and the expected number of repeats between the two
special blocks is one when $s>0$. Apply
[Du, Lemma 2.1](https://arxiv.org/abs/2612.11388) to the distinct
pairs and average. This gives the proposed upper bound.

## How optimal words split into two classes

Minimize exactly on the finite simplex of laws on length-$T$ words.
Every support word has the optimal failure probability against a fresh
draw from the minimizing law, by first variation of the symmetric
quadratic form. Use the same classification at all prefixes. Visits to
letters occurring more than $n^{2/3}$ times in the **full** word are
waits and all others moves. All lengths below are divided by $n$.

By Du, Lemma 2.2 (or the same argument with this bounded horizon),
for fixed words the failure probability is, uniformly up to $o(1)$,
$$
 e^{-Z}\prod_j(1-b_j)\prod_i(1-c_i).                     \tag{1}
$$
Here $Z$ is the normalized number of distinct move-move pairs, and
$b_j$ is the normalized number of distinct moving letters of one
word opposite waiting letter $j$ of the other, with $c_i$ for the
reverse direction. In particular with move counts $x,y$ and their
overlap $z$, failure is at least
$$
 G(x,y,z)-o(1),\qquad
 G(x,y,z)=(1-x+z)_+(1-y+z)_+e^{-z}.                       \tag{2}
$$

First consider only the first $n$ dates. Put $q=e^{-1}$ and $a=0.30$.
For feasible $x,y,z$,
$$
 G(x,y,z)\ge (1-x)(1-y)+qz+az(1-z).                       \tag{3}
$$
Indeed, for $r=2-x-y\in[1-z,2-2z]$ the difference from the first
term is at least $z[(r+z)e^{-z}-r^2/4]$. The bracket increases in
$r$ since $e^{-z}\ge1-z$. At $r=1-z$ put $l=1-z$.
The bracket is at least $q(1+l+l^2/2)-l^2/4\ge q+0.30 l$.

Let $X,Y$ be independent normalized move counts on these dates,
$\mu=\mathbb E X$, $D=\mathbb E X(1-X)$, and $V$ the variance over
dates of the marginal move probabilities $m_t$. For the random overlap
$z$, $\mathbb E z=\mu^2+V$ and
$$
 \mathbb E z(1-z)\ge\mathbb E z(1-X)
 =n^{-1}\sum_t m_t\mathbb E[(1-X)\mathbf1_{\{\text{first word moves at }t\}}]
 \ge\mu D-\sqrt{VD}.
$$
The weights multiplying $m_t$ lie in $[0,1]$ and average to $D$.
The prefix failure exceeds the full failure by at most $h$ since each
additional visit has unconditional hit probability $1/n$. The upper
bound is at most $p+o(1)$ by ignoring the last visits. Thus (3) yields
$$
 (1+q)(\mu-(1-p))^2+qV+a\mathbb E z(1-z)\le h+o(1).
$$
Hence $|\mu-(1-p)|\le0.018$ and $0.71<\mu<0.75$ eventually.
Completing the square in $\sqrt V$ gives
$a(\mu-a/(4q))D\le h+o(1)$, so $D\le7h+o(1)$.

For any fixed support word of prefix move count $x$, against a
random opponent of prefix move count $Y$, we have
$z\ge xY-Y(1-Y)$ from $z\ge(x+Y-1)_+$, and $z(1-z)\ge z(1-x)$.
Apply (3) and first variation, allowing again for $h$ additional
normalized visits. This gives
$$
 (1-\mu)(1-x)+q\mu x+a\mu x(1-x)
 \le p+\rho,\qquad \rho=h+(a+q)D+o(1).
$$
The error is uniform on the support. We claim that both endpoint
values $1-\mu,q\mu$ are at most $p+\rho$. Their difference in absolute
value is at most $(1+q)0.018<0.025$. At a support value $x\le\mu$,
the last term dominates $0.025x$, so the left side is at least
$1-\mu$. At a support value $x\ge\mu$ it similarly dominates
$0.025(1-x)$ and the left side is at least $q\mu$.
Since the endpoint deviations from $p$ have opposite signs in ratio
$1:q$, both values are at least $p-\rho/q$. Thus
$$
 a\mu x(1-x)\le(1+1/q)\rho\le 0.0064+o(1).
$$
This excludes $0.039\le x\le0.961$ for all sufficiently large $n$.
Consequently with $\eta=0.04$, on the full horizon every support
word has either at most $\eta$ moves (class L) or at most $\eta$
waits (class H). The mass $P$ of L is in $[0.21,0.30]$ since
$1-\mu/0.961\le P\le (1-\mu)/0.961$ and
$|\mu-(1-p)|\le0.018$.

## How repeated visits constrain the light travellers

In the rest of the proof replace $h$ by $s/n$, changing the target
by $o(1)$. Fix any class H word with wait count $y\le\eta$. For a
class L opponent define
$$
 d=1-\#\{\text{distinct H moving letters opposite L waits}\}/n,
 \qquad v=\min(d,\eta).
$$
For this pair (1) gives failure at least $0.8v-o(1)$. Indeed
$Z\le\eta$ and the product for the L moves is at least $1-\eta$.
In the other product the factors are $1-b_j$ with
$\sum b_j\le1+h$, $\max b_j\le1-d$. If the maximum exceeds $0.9$,
the product is at least $d(0.9-h)$. Otherwise
$\log(1-b_j)\ge-3b_j$ and the product is at least $e^{-3(1+h)}$.

Let $m$ be one minus the normalized count of distinct H moving letters.
Then $m\le d$, and the count of H visits beyond the first to each
moving letter totals $h-y+m$. For an L move set of size $x$ we have
$x\le h+d$ by counting possible mixed dates, hence $x\le h+v$.
There is a **single** set $R$ depending only on the fixed H word such
that for each L opponent
$$
 |R|/n\le2h-y+2v,\qquad
 \#\{\text{L moves outside }R\}/n\le v .                  \tag{4}
$$
If $m\le\eta$, take the H waits and every occurrence of each repeated
H moving letter. Its normalized size is at most $y+2(h-y+m)$.
Every L move outside misses a distinct H letter occurring just once.
If $m>\eta$, take the empty set and use $v=\eta$.

Take two independent L opponents. Delete arbitrary excess moves down
to at most $h$ from each, with normalized cost in (2) at most the sum
of their $v$'s. Indeed a single deletion changes just one linear factor
if the other word waits. If the other word moves, writing $x$ for its
move count, the varying part has the form $(1-x+z)e^{-z}$ with
derivative bounded by one, the other linear factor staying fixed. Denote the resulting
sizes by $u,u'$ and overlap by $z$. With $\bar v$ the mean against
the fixed H word, (4) and $r^2\ge r-1/4$ on $R$ applied to the
post-deletion move probabilities give
$$
 \mathbb E z\ge\mathbb E u-\bar v-|R|/(4n)
 \ge\mathbb E u-h/2+y/4-3\bar v/2 .
$$
Put $b=(e^{-h}-(1-h)^2)/h$ with value one at zero. Then
$0.99\le b\le1$ and
$$
 G(u,u',z)\ge (1-h)^2+(1-h)(2h-u-u')+bz.
$$
Indeed $G(u,u',z)-(1-u)(1-u')$ decreases in each size, since
$(1-u'+z)e^{-z}\ge1-u'$ for $z\le u'$. At $u=u'=h$ take the chord
on $[0,h]$ of the concave function $(1-h+z)^2e^{-z}$.
Since $2(1-h)\ge b$, averaging and charging for both deletions gives
the L-L lower bound
$$
 A+b y/4-3.5\bar v-o(1).                                  \tag{5}
$$
This is where two disjoint special blocks attain the overlap bound.

## Combining the three pair costs

Average (5) over class H. Write $Y_0$ for the average H wait count
and $V_0$ for the mean $v$ over cross pairs. Two H words with wait
counts $y,y'$ and common wait length $w$ have occupation bound (2)
equal to
$$
 K e^w g(y-w)g(y'-w),\qquad g(t)=(1-t)e^t .
$$
As $g(t)\ge1-0.53t^2$ by integrating $g'(t)=-te^t$ on $[0,\eta]$, the H-H mean failure is at least
$K(1-1.06\eta Y_0)-o(1)$. The total is therefore at least
$$
 P^2 A+(1-P)^2 K+
 [P^2 b/4-1.06\eta(1-P)^2 K]Y_0+
 [1.6P(1-P)-3.5P^2] V_0-o(1).
$$
Both brackets are positive throughout $0.21\le P\le0.30$. Minimizing
the first two terms proves the theorem.

For overlap checks see [the source log](../r122-symmetric-rendezvous-at-the-deadline/PRIOR.md). Additional searches
combining “deadline” with “symmetric rendezvous” or “Anderson-Weber”
on GitHub and DataCite located Long's D1 discussion and no corresponding
formula. This is a draft, with no assertion of exhaustive priority.
