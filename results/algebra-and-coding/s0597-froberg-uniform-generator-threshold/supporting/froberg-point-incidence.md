# Arbitrarily many appended forms below the complete-intersection boundary

Let $S$ be a polynomial ring in $n\ge3$ variables over a characteristic-zero field. Fix $d_1,\dots,d_{n-1}\ge2$, and write
$$
     N=\prod_{j=1}^{n-1}d_j,\qquad \tau=\sum_{j=1}^{n-1}(d_j-1),\qquad
     H(q)=[z^q]\frac{\prod_{j=1}^{n-1}(1-z^{d_j})}{(1-z)^n}
$$
with $H(q)=0$ for negative integers. This is the cumulative Hilbert function of $\prod_j(1+\cdots+z^{d_j-1})$. Thus $H(q)=N$ for $q\ge\tau$, and $H(\tau-1-q)=N-H(q)$.

**Theorem.** For any nonempty list of positive integers $q_1,\dots,q_b$, let $m=\min q_i$. If
$$
                         \big(N-H(m)\big)^2\le N,             \tag{1}
$$
then the full Hilbert series of $S$ modulo general forms of degrees $d_1,\dots,d_{n-1},q_1,\dots,q_b$ is
$$
           \left[\frac{\prod_j(1-z^{d_j})\prod_i(1-z^{q_i})}{(1-z)^n}\right]_+ .
$$
Here $[\,]_+$ truncates at the first nonpositive coefficient. In particular there is **no bound on the number of appended forms**, no condition on their total deficit, and no successive comparison between the $d_i$.

For example, if all $d_i=d\ge2$ then every list with $q_i\ge(n-1)(d-1)-\lfloor\sqrt d\rfloor$ works. Indeed $N=d^{n-1}$, and the deficit is at most $H(\lfloor\sqrt d\rfloor-1)\le\lfloor\sqrt d\rfloor^{n-1}$ by counting exponent vectors in a box.

The earlier [complete-intersection terminal theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/froberg/froberg-ci-terminal.md) proves the same conclusion under $\sum_i(N-H(q_i))<N$. The new result is complementary: for example take arbitrarily many copies of the displayed minimum degree. Neither condition is asserted necessary. The earlier theorem also gives maximal rank in all degrees $t\ge\tau-1$ without any deficit condition. The new ingredient here is an incidence bound **below** this boundary.

## 1. Uniform evaluations

It suffices to prove generic ranks after extension of the field. Take the first $n-1$ equations as a general reduced complete intersection of $N$ projective points, with homogeneous coordinate ring $R$. Their ideal is saturated by Cohen–Macaulayness in positive dimension. Thus evaluations, after choosing representatives of the points, identify each $R_q$ with an $H(q)$-dimensional subspace of the $N$ coordinates. Every subset of $l$ evaluations has rank $\min(l,H(q))$ on $R_q$.

For the last assertion take the first $n-2$ general equations to cut out a smooth integral curve by Bertini. The last equation is a generic hyperplane section of its degree-$d_{n-1}$ Veronese embedding inside its span. By the classical uniform position theorem in the form of the full symmetric sectional Galois group in characteristic zero (see [Kadets, Proposition 1.1](https://arxiv.org/pdf/1809.07293#page=1)), the Galois group acts as the full symmetric group on the $N$ points. Evaluation ranks in each **original degree** are invariant under this action: the curve and inverse of its Veronese embedding on the image are defined over the base before taking the generic hyperplane, and changing representatives only rescales rows. A rank-$H(q)$ subset exists because all evaluations have that rank, so every subset of that size works. The other sizes follow.

## 2. A double-incidence criterion

Let $t$ be any degree, retaining only the active indices $q_i\le t$. Let $B$ be their number, and assume $B>0$. Put
$$
     L=H(t),\quad h_i=H(t-q_i),\quad A=\sum_i h_i,\quad
     c_i=L-H(q_i),\quad c=\max_i c_i=L-H(m).
$$
For general $f_i\in R_{q_i}$ consider
$$
      M_f:\ V=\bigoplus_i R_{t-q_i}\longrightarrow W=R_t,\qquad
                   g\longmapsto\sum_i f_i g_i.
$$
Write $P=\bigoplus_i R_{q_i}$ for the parameter space. We claim maximal rank whenever
$$
                   A-B+c<\max(A,L).                           \tag{2}
$$

Form the common bilinear incidence
$$
 \mathcal Z=\big\{([g],[\beta])\in\mathbb P V\times\mathbb P W^*:
            \ \beta(g_i R_{q_i})=0\ \text{for all }i\big\}.
$$
We have
$$
                    \dim\mathcal Z\le A-B+c-1                    \tag{3}
$$
when nonempty. To see this, choose one $g_j\ne0$, normalizing a coordinate in that summand. Stratify by its exact set of $z$ zero evaluations. By uniformity the possible normalized $g_j$ have dimension at most $h_j-z-1$. Multiplication by $g_j$ on $R_{q_j}$ loses at most $z$ dimensions since its kernel is supported on those $z$ coordinates. Hence the projective choice of $\beta$ annihilating this image has dimension at most $c_j+z-1$. Finally for each $i\ne j$ the test $\beta(g_i R_{q_i})=0$ imposes at least one linear condition on $g_i$ because products from $R_{t-q_i}$ and $R_{q_i}$ span $R_t$ and $\beta\ne0$. Adding gives (3); zero evaluations have cost exactly sufficient to offset the possible rank loss.

For clarity, $\dim\mathcal Z\le\max(A,L)-2$ suffices for generic maximal rank for any linear matrix family. Indeed the full right-kernel incidence $\{([g],f):M_f g=0\}$ has dimension at most $\dim P-1$ when $A\le L$: where $P\to W,\ f\mapsto M_fg$ has corank $r=0$, the bound follows from $A-1+\dim P-L\le\dim P-1$. Where $r>0$, the projective $[g]$ stratum has dimension at most $\dim\mathcal Z-(r-1)$ by its fibre in $\mathcal Z$, and the allowed $f$ have dimension $\dim P-L+r$. The sum is again at most $\dim P-1$. When $L\le A$, interchange the two sides by transposition; the same $\mathcal Z$ controls the incidence of nonzero left kernels. This proves (2).

## 3. Uniform number of generators and truncation

For $t<\tau$ put $C=N-H(m)$ and $h=H(t-m)$. If $B>c$ then (2) holds already. If $1\le B\le c$, we have
$$
     A-B+c\le B(h-1)+c\le ch,\qquad
     \frac{ch}{L}
       =\left(1-\frac{H(m)}{H(t)}\right)H(t-m)
       \le \frac{(C-1)C}{N-1}<1 .
$$
Here $H(t)\le N-1$, $H(\tau-1-m)=C$, and the strict final inequality follows from (1) (for $C\le1$ the current case is empty). Thus (2) again holds. No active indices means a zero-dimensional source and needs no estimate.

For $t\ge\tau$, the target is the whole coordinate space. For each active index,
$$
            h_i\ge N-H(q_i)+1.
$$
This follows from symmetry and strict growth up to $\tau$ if $q_i\le\tau$; above $\tau$ it just says $h_i\ge1$. Prescribe any set of exactly $h_i$ points for that index and choose $f_i$ supported exactly there. Indeed, vanishing on the complement imposes fewer than $H(q_i)$ independent conditions and no additional point is then forced to vanish by uniformity; the field is infinite. The image of this summand is the whole coordinate subspace on those points by uniform evaluation. The chosen sets may be arranged disjointly if their sizes total at most $N$, or to cover all points otherwise. Hence each map has maximal rank. The rank tests are open, so the finitely many tests up to the first zero hold together for general $f_i$. A zero necessarily occurs by $t=\tau+m$.

The passage to truncation is the same as in §3 of the earlier terminal theorem; here are the details to avoid requiring its summed-deficit hypothesis. Below the actual first zero $t_*$ the maps are injective. Thus no pair $q_i+q_j$ with distinct indices can occur there: at that degree the corresponding Koszul relation would be a nonzero kernel vector. (Each $f_i$ is generically nonzero in $R$.) Hence the earlier Hilbert coefficients are precisely the signed coefficients. At $t_*$ the map is onto. Any pair contributions there are at the minimum pair sum, and there are no triple contributions. All the pair relations at this degree are linearly independent: in the coordinate of a fixed index $i$, the participating $f_j$ of degree $t_*-q_i<t_*$ are linearly independent by injectivity at that smaller degree applied to constant coefficients. Thus the source excess over target at $t_*$ accounts for every pair correction, so the signed coefficient is nonpositive as required.

In particular the double-incidence test (2) also gives an individual maximal-rank criterion outside (1).

## 4. A mixed refinement

One may replace (1) by requiring that the $\max(0,\min(b,C-1))$ largest deficits total strictly less than $N$, with $C=N-H(m)$. In fact, for $t<\tau$ and $B\ge C$ criterion (2) applies since $c\le C-1$. If $B<C$, the active subset has total deficit $<N$. The earlier terminal theorem applied to this subset gives maximal rank in the desired degree. Equivalently, at degree $\tau-1$ choose supports for each active form consisting of one common point and its $N-H(q_i)$ private points, all private sets disjoint; this is possible by §1. Restricting the sum to its private points recovers each source form by uniform evaluation, so the map is injective there, hence also below by multiplication by a linear form missing the points. The same proof in §3 of the present note treats $t\ge\tau$ and the truncation.
