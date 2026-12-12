# Nonrepetitive chromatic roots are dense in the complex plane

[Sivaraman’s 2017 Barbados problem 5, final question](https://web.math.princeton.edu/~pds/barbados17/openproblems2017.html) asks what can be said, in the spirit of Birkhoff, of the roots of the nonrepetitive chromatic polynomial of planar graphs.

**Theorem.** These roots are dense in the whole complex plane. It suffices to take trees of radius at most two and graphs obtained from such trees by adding a universal vertex. In particular all the graphs may be taken to be planar of treewidth at most two. In fact trees alone suffice and the smallest diameter bound giving density is five. See the [source notes](SOURCES.md). The first two families of trees give density for $\operatorname{Re} z\le 3/2$ and $\operatorname{Re} z\ge 2$.

Write $P_G(z)$ for the number of vertex colorings with $z$ colors in which no simple path on $2l$ vertices, $l\ge1$, has two identically colored halves in order. This count on nonnegative integers extends to a polynomial, by summing falling factorials over allowed partitions into color classes.

## Two tools

We use a standard harmonic argument for zeros, as in the study of chromatic roots by [Sokal](https://arxiv.org/abs/cond-mat/0012369). On a disk let $f_m$ be holomorphic functions with $m^{-1}\log |f_m|$ locally uniformly bounded above. Suppose on two nonempty open subsets these normalized logarithms converge pointwise to two different harmonic functions defined throughout the disk, one on each open subset. Then every sufficiently large $m$ has a zero in the disk. Otherwise pass to a zero-free subsequence. The normalized logarithms are then harmonic and have a locally uniformly converging subsequence with a harmonic limit, since they are locally bounded above and bounded below at one point. Indeed on a smaller disk containing that point subtract them from a common upper bound and apply Harnack's inequality and interior estimates, then exhaust the disk. By uniqueness of harmonic continuation the limit must equal both functions everywhere, a contradiction.

For a tree rooted at a center with branches (children of the center) each bearing some leaves, write
$$
 q=z-1,\qquad w=q/(q-1).
$$
A proper coloring fails nonrepetitiveness just when a branch sharing its color with another branch has a leaf using the center color. Indeed all forbidden paths beyond edges have four vertices and are leaf–branch–center–branch up to reversal. Thus a branch with $k$ leaves gives weight $q^k$ when its color is unique among branches, and $(q-1)^k$ otherwise. We use this special case of the [diameter-five formula](../../../partials/wave-12-3-nonrepetitive-diameter-five/PROOF.md). Identities obtained by counting for large integer $z$ continue as polynomial identities after clearing denominators.

## Left half-plane

Let all $m$ branches have $k$ leaves each. With $\lambda=w^k-1$, we obtain
$$
 P_G(z)=z(q-1)^{km}m!\,[x^m]\big(e^x+\lambda x\big)^q.              \tag{1}
$$
In the exponential generating function the set of branches assigned a given color has weight one except for a singleton, of weight $w^k$. For nonintegral $q$ take the power with value one at zero.

Consider $g_\lambda(x)=e^x+\lambda x$ near $\lambda=-1$. At $-1$ it has precisely two zeros of smallest modulus, a simple conjugate pair. Indeed $e^x=x$ has no real solution and has a nonreal solution $x=y\cot y+iy$ with $0<y<\pi/2$, by solving $e^{y\cot y}\sin y/y=1$ using the intermediate value theorem. Its zeros are simple, and those of a given modulus have the same real part $\log|x|$, hence occur in just one pair. Thus in a small neighborhood of $-1$, two holomorphic branches $\rho_+,\rho_-$ of zeros remain strictly nearer zero than all others, by the argument principle on a fixed circle. They are conjugate for real $\lambda$. Their log moduli cross there, because
$$
 \frac{\rho'_\pm}{\rho_\pm}=\frac{-1}{\lambda(1-\rho_\pm)}
$$
have different imaginary parts. In particular the difference of the log moduli is nonconstant harmonic.

Let $z_*$ be a point with $0<|w|<1$ and $q\notin\mathbb Z$. Arbitrarily close to it we can choose $z_0$ with $q\notin\mathbb Z$ and $\lambda(z_0)$ real and as near $-1$ as desired, for a sufficiently large fixed $k$. Indeed approximate the argument of $w$ by a multiple of $2\pi/k$, keeping its modulus fixed, and invert the Möbius map. At $z_0$ the two zeros tie and in any small disk about it both strict orders occur, since $\lambda$ is locally invertible.

Apply the harmonic argument to $f_m(z)=[x^m]g_{\lambda(z)}(x)^q$ on such a disk. There is a local uniform exponential bound on $|f_m|$ by Cauchy's estimate on a small circle around zero. Wherever one zero $\rho$ is strictly nearest,
$$
 m^{-1}\log|f_m(z)|\longrightarrow -\log|\rho|.
$$
To verify this at a fixed $z$, factor $g_\lambda(x)^q=(1-x/\rho)^q H(x)$, with $H$ analytic and nonzero on a disk of radius greater than $|\rho|$. Write $a_m=(-1)^m\binom qm\sim m^{-q-1}/\Gamma(-q)$ by the gamma ratio asymptotic. Then $\rho^m f_m/a_m\to H(\rho)$ by convolution. For terms indexed by $j\le m/2$ the ratios $a_{m-j}/a_m$ are bounded and tend to one for fixed $j$, while for larger $j$ they grow at most polynomially and $\rho^j[x^j]H$ decays exponentially. This proves the claimed limit.

The two distinct harmonic limits force zeros by (1). By closure, this gives density throughout $\operatorname{Re} z\le 3/2$, since $|w|<1$ is the strict half-plane.

## Right half-plane

Now take $p$ bare branches and two further branches bearing $k$ leaves each. Expanding the weight $1+(w^k-1)$ on each of the two branches with unique colors gives
$$
 \frac{P_G(z)}{z(q-1)^{2k}q^{p+2}}
 =1+2(w^k-1)w^{-(p+1)}
   +w^{-1}(w^k-1)^2\left(\frac{q-2}{q}\right)^p.                 \tag{2}
$$
For example, marking both as unique gives $q(q-1)$ ordered choices for their colors and $(q-2)^p$ choices on the other branches.

Work near any $z_0$ with $\operatorname{Re} z_0>2$, $q\ne2$, and write
$$
 u=\log|w|>0,\qquad v=\log|q/(q-2)|>0.
$$
We can assume $v_0\ne 2u_0$ at the chosen point by an arbitrarily small perturbation. Indeed $v-cu$ is nonconstant on every disk for each real $c$, since the logarithmic derivatives of $q/(q-2)$ and $w$ have different poles.

Take $k=\lfloor\tau p\rfloor$. For $\tau>0$ the three terms on the right of (2) have exponential rates, in log modulus divided by $p$,
$$
 0,\qquad (\tau-1)u,\qquad 2\tau u-v .
$$
If $v_0<2u_0$, take $\tau=v_0/(2u_0)$ so the first and third tie strictly above the second at the chosen point. If $v_0>2u_0$, take $\tau=v_0/u_0-1$ so the second and third tie strictly above the first. In either case the difference of the tying rates is nonconstant harmonic, hence changes sign on every small disk around the point. In each open region of strict dominance the normalized logarithm of the sum converges to the dominant rate, and the sum has a locally uniform exponential upper bound throughout. The harmonic argument gives zeros arbitrarily close to $z_0$. This proves density on the closed half-plane $\operatorname{Re} z\ge 2$.

## A short completion for planar graphs

For the cone $G^+$ obtained by adding a universal vertex, one has
$$
 P_{G^+}(z)=zP_G(z-1).
$$
Properness makes the new color unique, so no repetitive path can use that vertex. Cones over trees are planar, since trees are outerplanar, and have treewidth at most two by adding the new vertex to every bag of a width-one decomposition. Coning the first family gives density up to $\operatorname{Re} z=5/2$, completing the proof.

## The remaining strip with trees alone

In fact **trees of diameter at most five suffice for density in the whole plane**. We fill $3/2<\operatorname{Re} z<2$. Put
$$
 a=q-2,\qquad b=q,\qquad c=q-1,\qquad
 A=\log|a/b|,\qquad B=\log|b/c|.
$$
Here $|a|>|b|>|c|>0$ so $A,B>0$. Take the tree with center edge colored $L,R$, with two left branches each bearing $k$ leaves, one right branch bearing $l$ leaves, and $p$ additional bare right branches. The colors distinct from both $L,R$ are called ordinary. Call the right branch bearing leaves the marked branch.

We describe the leading terms of $P_G(z)/(zq)$, using the [diameter-five formula](../../../partials/wave-12-3-nonrepetitive-diameter-five/PROOF.md). Normalize further by $b^{2k+l+p}$. In the table a rate is the log modulus of the exponential factor after normalization, before division by $k$. All multipliers are functions of $z$ independent of $k,l,p$.

| Left colors | Marked color and its multiplicity on right | Upper bound on rates |
|---|---|---|
| At least one $R$ | Any | $(p+l)A-kB$ |
| Both ordinary | Not used on left | $0$ |
| Same ordinary | Used on left, unique on right | $2kA-pB$ |
| Same ordinary | Used on left, repeated on right | $\max(2kA-lB,lA-2kB)$ |
| Different ordinary | Used on left, unique on right | $0$ |
| Different ordinary | Used on left, repeated on right | $lA$ |

Here is the calculation. Ignoring six-vertex repetitions, the leaf choices per vertex at an ordinary branch are $b$ if its color is unique on its side, $c$ otherwise. A branch using the opposite center color allows $c$ choices per leaf. Such branches cannot occur on both sides. If the marked color is an ordinary color used on the left, write $X,Y$ for the leaf choices without the six-vertex restriction on that left color and on the marked branch, respectively. If there are $m$ left leaves in that color, the joint factor is
$$
 (X-1)^m Y^l+X^m(Y-1)^l-(X-1)^m(Y-1)^l.                       \tag{3}
$$
This avoids simultaneous use of $R$ on those left leaves and $L$ on the marked leaves. Other leaves contribute separately.

When neither left branch uses $R$, the bare branches have $b^p$ assignments before any multiplicity condition. For uniqueness of the marked color this becomes $c^p$, and for repetition it becomes $b^p-c^p$. If the marked color is $L$, ignore multiplicity and use $b^p$. Substitution in (3) gives the final five rows, with $X=c,m=2k$ for equal left colors and $X=b,m=k$ plus a factor $b^k$ for distinct ordinary left colors. For the first row the bare branches cannot use $L$, so their factors for uniqueness and repetition are $a^p$ and $c^p-a^p$. At least one left branch then contributes $c^k$, its possible ordinary companion is unique on the left and so gives at most $|b|^k$ in modulus term by term, while the marked and bare factors are bounded term by term by $|a|^l$ and $|a|^p$. This gives the first row.

The third and sixth rows each attain their listed bound in just one exponential term after collecting choices of colors. Before the normalization by $b^{2k+l+p}$ these terms are
$$
 c\,a^{2k} b^l c^p,\qquad
 2c(c-1)\, b^{2k} a^l b^p.                                     \tag{4}
$$
Indeed in the third row there are $c$ choices of ordinary color and the first summand of (3) dominates. In the sixth row there are $c(c-1)$ ordered choices on the left, two choices of the marked color and the second summand of (3) dominates, with $b^p$ from the bare branches. Both multipliers are nonzero in the strip. All expansions here use boundedly many terms, with identities first counting large integral color sets and then continuing polynomially.

Fix a point of the strip, denoting values there by subscripts zero. Take a small constant $\delta>0$ and choose
$$
 \frac lk\longrightarrow 2-\delta=\lambda,\qquad
 \frac pk\longrightarrow \delta A_0/B_0=\mu.
$$
Choose $\delta$ small enough that $0<\mu<\lambda$ and $\mu A_0<B_0$. Then the two terms in (4) have equal limiting normalized rates per $k$, namely $2A_0-\mu B_0=\lambda A_0$, strictly above every other term by the table. The two harmonic rates $2A-\mu B$ and $\lambda A$ have nonconstant difference by their distinct logarithmic singularities. Therefore on arbitrarily small disks around the point both regions of strict dominance occur. The harmonic argument applies once again and proves the asserted density with trees alone.

## Why diameter five is necessary

There is an absolute $\delta>0$ such that no tree of diameter at most four has a nonrepetitive chromatic root in
$$
             |z-2|<\delta,\qquad \operatorname{Re}z<2.
$$
Write $q=z-1$ and $w=q/(q-1)$. Root the tree at a center. Suppose $m$ branches have positive leaf counts $k_1,\ldots,k_m$ and $p$ branches are bare. Put $x_i=(w^{k_i}-1)^{-1}$, so $|x_i|\le 2\delta$ for small $\delta$. Expanding on the subset marked as uniquely colored, as in (2), and removing the nonzero factor $z(q-1)^{\sum k_i}\prod_i x_i^{-1}$ gives
$$
 \sum_{t=0}^m (q)_{m-t}\,(q-m+t)^{p+t}\,e_t(x),                \tag{5}
$$
where $(q)_j$ is falling and $e_t$ elementary symmetric. For $m=0$ this is nonzero. For $m=1$ the second term relative to the first is $x_1(q/(q-1))^p$, so that normalization is unsuitable. Instead use the exact double-star formula
$$
 P_G=zq(q-1)^{p+k_1}(w^p+w^{k_1}-1).
$$
This is nonzero since $|w|>3$ and $k_1\ge1$, whether the exponents coincide or are different.

Let $m\ge2$. Divide (5) by its constant term. Write $R_t$ for the coefficient of $e_t$ in the result. For $0\le t\le m-3$,
$$
 R_0=1,\qquad \frac{R_{t+1}}{R_t}=r_t
    =\left(1-\frac1{m-q-t}\right)^{p+t}.                          \tag{6}
$$
In particular $|R_t|\le1$ for $t\le m-2$. For the last two coefficients, directly from (5),
$$
 |R_{m-j}|=\frac{|q-j|^{m-j}}{\prod_{h=j}^{m-1}|q-h|}
             \left|\frac{q-j}{q-m}\right|^p\qquad (j=0,1).
$$
The last factor is at most one by $\operatorname{Re}q<1$. The product in the denominator is at least a constant times $|q-1|$ uniformly for $m\ge2$. Hence after multiplication by $|e_{m-j}(x)|$ both exceptional terms are $O(m(4|q-1|)^{m-1})$. This already suffices for bounded $m$, since in fact $|x_i|\le2|q-1|$.

We prove a uniform estimate for the other terms, for large $m$. Put $D=\lfloor m/20\rfloor$, $P=p/m$, and introduce an auxiliary variable $y$ in
$$
 Z(y)=\sum_{t\le m-2} R_t e_t(x)y^t .
$$
We will show that the formal logarithm through degree $D$ has small coefficients. For a series $F$ use $\|F\|_d=\sum_{j=0}^d 2^j |[y^j]F|$, a submultiplicative norm modulo $y^{d+1}$.

### Interaction weights

Through degree $D$ we can write $Z$ as a sum over subsets $S\subseteq[m]$, with weight
$$
          y^{|S|}\prod_{i\in S} (x_i r_0)
          \prod_{B\subseteq S,\ |B|\ge2} w_B ,
 \qquad w_B=\exp(b_{|B|}),\qquad
 b_k=\Delta^{k-1}f(0),\quad
 f(s)=-(p+s)\int_0^1\frac{du}{m-q-s-u}.
$$
Here $\Delta f(s)=f(s+1)-f(s)$ and set $b_k=0$ for $k>D$. This follows from $\exp f(t)=r_t$ and the Newton difference formula, summing over $t$ in (6). For $2\le k\le D$,
$$
 \operatorname{Re} b_k\le0,\qquad
 |b_k|\le C(1+P)(k-1)!(2/m)^{k-1}.                             \tag{7}
$$
Indeed $b_k$ is the integral of $f^{(k-1)}$ on a unit cube, at the sum $s$ of its coordinates. With $h=k-1$ the derivative is
$$
 -h!\int_0^1\left(\frac{p+s}{(m-q-s-u)^{h+1}}+
                  \frac{1}{(m-q-s-u)^h}\right)du .
$$
On this range the denominator base has real part at least $m/2$ and argument at most $2\delta/m$ in absolute value. This proves (7), and similarly $|r_0|\le e^{-P/2}$.

Allow the following reductions of this subset model. Delete a variable by forbidding its vertex, or fix a vertex as present, removing its own activity and multiplying each remaining weight on a nonempty set $B$ by the weight on $B$ together with that vertex. We include singleton activities (without $y$) as weights in this prescription. In the latter reduction we may perform any subset of these multiplications, each at most once. Thus after $t$ reductions all singleton activities are bounded by $2\delta e^{-P/2}$, all higher weights have modulus at most one, and any current weight $w'_B$ for $|B|=k\ge2$ satisfies
$$
 |1-w'_B|\le\sum_{h=0}^{t}\binom th |b_{k+h}|
 \le C'(1+P)(k-1)!(3/m)^{k-1}\qquad(t\le D).
                                                                  \tag{8}
$$
Indeed each original factor that survives contributes to precisely the set left after removing the reduced vertices from its index set. Use $|1-e^b|\le|b|$ for $\operatorname{Re} b\le0$, then sum the series $\sum_h\binom{k+h-1}h(2t/m)^h=(1-2t/m)^{-k}$.

### Formal ratios

For any reduced model let its partition sum be $Z'$ and let $Z'_{-i}$ be the sum excluding vertex $i$. With $a=16\delta$, we claim
$$
      \|Z'/Z'_{-i}-1\|_d\le a
      \qquad\text{whenever }t+d\le D.                             \tag{9}
$$
All formal divisions are valid since the sums have constant term one. Use induction on $d$, the case zero being immediate. Write $Z'/Z'_{-i}-1$ as $y$ times the activity of $i$ times the ratio of the fully present and the absent reductions at $i$. Telescope this latter ratio by applying the individual multiplications one at a time. When the current weight on a set $B$ of size $k\ge1$ is multiplied by $w'_{B\cup\{i\}}$, the partition sum changes by the factor
$$
           1+(w'_{B\cup\{i\}}-1)\,M_B,
$$
where $M_B$ is the current sum restricted to sets containing $B$, divided by the current unrestricted sum.

In the norm of order $d-1$, $M_B$ vanishes for $k>d-1$, and otherwise has norm at most $(2a)^k$ when $a<1/2$. Indeed order the $k$ vertices of $B$ and telescope their successive inclusion ratios. Each ratio is $1-Z''_{-j}/Z''$ in the model after making the previous vertices present. By (9) at lower order its norm is at most $a/(1-a)$, and each factor has zero constant term. Thus only coefficients through degree $d-k$ are needed in each factor. The deepest such model has used $t+1+(k-1)=t+k$ reductions, so the induction hypothesis applies through that degree.

Using (8), the norm through degree $d-1$ of the ratio of the present and absent reductions is at most
$$
 \exp\left(\sum_{k\ge1}\binom mk C'(1+P)k!(3/m)^k(2a)^k\right)
 \le \exp(C''(1+P)a)
$$
for sufficiently small absolute $a$. Restoring $y$ and the singleton activity gives at most $4\delta e^{-P/2}\exp(C''(1+P)a)\le a$ if $\delta$ is sufficiently small. This proves (9).

### From the formal estimate to nonvanishing

To sum logarithms over all vertices, observe that forbidding any number of vertices at the outset does not change (7) or the initial singleton bound. Thus (9) applies with $t=0$ on any induced submodel, using the original $m,P,D$. Telescoping along successive deletions and applying the logarithm series shows that the degree-$D$ truncation $L$ of $\log Z$ has $\|L\|_D\le2am$. In particular $|\exp L(1)|\ge e^{-2am}$, and the sum of absolute coefficients of $\exp L$ above degree $D$ is at most $2^{-D}e^{2am}$ by the weighted coefficient norm. Its lower coefficients agree exactly with those of $Z$. Since $|R_t|\le1$ for $t\le m-2$, the corresponding tail of $Z$ is at most $2^{-D}(1+4\delta)^m$. For small enough fixed $\delta$ these two errors and the two exceptional terms are together less than $e^{-2am}$ for all sufficiently large $m$. The lower threshold for $m$ can be taken uniformly as $\delta$ decreases. Shrinking $\delta$ once more handles the finitely many smaller values of $m$, proving nonvanishing and the claimed sharp diameter threshold.
