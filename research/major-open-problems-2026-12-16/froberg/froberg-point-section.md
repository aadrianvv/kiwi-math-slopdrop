# A direct point-section proof of the terminal Fröberg criterion

**Status.** This proves [the earlier terminal theorem](froberg-ci-terminal.md), Theorem 1, by uniform evaluation on a complete-intersection point section. The deficit inequality and unconditional terminal ranks are the same; this is a companion proof, not a new theorem or ranked entry.

Let $S$ be a polynomial ring in $n\ge3$ variables over a characteristic-zero field. Choose $d_1,\dots,d_{n-1}\ge2$, and write
$$
     N=\prod_{j=1}^{n-1}d_j,\qquad \tau=\sum_{j=1}^{n-1}(d_j-1),\qquad
     H(q)=[z^q]\frac{\prod_{j=1}^{n-1}(1-z^{d_j})}{(1-z)^n}
$$
with $H(q)=0$ for negative integers. This is the cumulative Hilbert function of $\prod_j(1+\cdots+z^{d_j-1})$. Thus $H(q)=N$ for $q\ge\tau$, and $H(\tau-1-q)=N-H(q)$.

**Theorem.** For any nonempty list of positive integers $q_1,\dots,q_b$, suppose
$$
                      \sum_{i=1}^{b} (N-H(q_i))<N .           \tag{1}
$$
Then the full Hilbert series of $S$ modulo general forms of degrees $d_1,\dots,d_{n-1},q_1,\dots,q_b$ is
$$
           \left[\frac{\prod_j(1-z^{d_j})\prod_i(1-z^{q_i})}{(1-z)^n}\right]_+ .
$$
Here $[\,]_+$ truncates at the first nonpositive coefficient. In particular $b$ is unrestricted and there are no successive lower bounds on the first $n-1$ degrees. This is not a full result for arbitrary degree lists.

For example, take $n=6$, $d_1=\cdots=d_5=q_1=d$, $b=3$ and $q_2,q_3\ge\lceil4.15d\rceil$. For all sufficiently large $d$ the theorem applies: $H(\tau-1-q_i)\le H(\lfloor0.85d\rfloor)$ for $i=2,3$ and the ratio of twice this bound to $H(d)$ tends to $2(0.85)^5<1$.

## 1. Uniform evaluations

It suffices to prove generic ranks after extension of the field. Take the first $n-1$ equations as a general reduced complete intersection of $N$ projective points, with homogeneous coordinate ring $R$. Their ideal is saturated by Cohen–Macaulayness in positive dimension. Thus, after choosing representatives of the points, evaluations identify each $R_q$ with an $H(q)$-dimensional subspace of the $N$ coordinates. Every subset of $l$ evaluations has rank $\min(l,H(q))$ on $R_q$.

For this last assertion take the first $n-2$ general equations to cut out a smooth integral curve by Bertini. The last equation is a generic hyperplane section of its degree-$d_{n-1}$ Veronese embedding inside its span. By the classical uniform position theorem in the form of the full symmetric sectional Galois group in characteristic zero (see [Kadets, Proposition 1.1](https://arxiv.org/pdf/1809.07293#page=1)), the Galois group acts as the full symmetric group on the $N$ points. Evaluation ranks in each **original degree** are invariant under this action: the curve and inverse of its Veronese embedding on the image are defined over the base before taking the generic hyperplane, and changing representatives only rescales rows. A rank-$H(q)$ subset exists because all evaluations have that rank, so every subset of that size works. The other sizes follow.

In particular, for any set of $l$ coordinates with $N-l<H(q)$, there is a form in $R_q$ supported exactly there. Vanishing on the complement cuts out a subspace not forced to vanish at any further point, and the field is infinite.

## 2. A common point at the critical degree

For general $f_i\in R_{q_i}$ consider
$$
         \bigoplus_i R_{t-q_i}\longrightarrow R_t,\qquad
                        (g_i)\mapsto\sum_i f_i g_i,
         \qquad h_i(t)=H(t-q_i).
$$
At $t=\tau-1$ we have $h_i(t)=N-H(q_i)$. Fix one common point. Assign to each index $i$ a set of $h_i(t)$ further points, pairwise disjoint by (1). Choose $f_i$ supported exactly on the common point and its assigned set. Restricting the displayed sum to any assigned set reads off precisely $g_i$ on that set up to nonzero diagonal factors. By uniform evaluation this determines $g_i$. Thus the map is injective, including the case of empty sets with zero source. It is consequently injective in all smaller degrees, since any kernel tuple could be multiplied to this one by a power of a linear form nonvanishing at every point.

For $t\ge\tau$, $R_t$ is the entire coordinate space. For each active index $t\ge q_i$,
$$
            h_i(t)\ge N-H(q_i)+1.
$$
This follows from symmetry and strict growth up to $\tau$ if $q_i\le\tau$; above $\tau$ it just says $h_i(t)\ge1$. Choose a set of exactly $h_i(t)$ points for that index and $f_i$ supported exactly there. The image of this summand is the whole coordinate subspace on those points by uniform evaluation. The chosen sets may be arranged disjointly if their sizes total at most $N$, or to cover all points otherwise. Hence the map has maximal rank. Each test is open, so the finitely many tests up to the first zero hold together for general $f_i$. A zero necessarily occurs by $t=\tau+\min q_i$.

In fact the maximal rank assertion in degrees $t\ge\tau-1$ holds without (1). At $t=\tau-1$ with larger total, choose assigned sets covering all $N-1$ noncommon points. Each image is exactly the $h_i(t)$-dimensional intersection of the coordinate subspace on its support with $R_{\tau-1}$, a hyperplane whose equation has no zero coefficient by uniform evaluation. Projecting away the common point identifies these images with the assigned coordinate subspaces.

## 3. Check of the truncation

Let $t_*$ be the first degree with zero quotient. Its existence and the preceding ranks show that for $t<t_*$ the Hilbert function equals $H(t)-\sum_i h_i(t)$. There are no pair corrections in these degrees: if $t\ge q_i+q_j$ for distinct indices, then
$$
         h_i(t)+h_j(t)\ge H(q_j)+H(q_i)>N
$$
by (1). Hence agreement with the signed coefficients holds below $t_*$.

At $t_*$ we have $\sum_i h_i(t_*)\ge H(t_*)$. If any pair sums occur in the signed coefficient, $t_*$ must equal the smallest such sum, so there are no triple corrections and each contributing pair adds one. If the smallest degree $m$ is unique and the next degree $M$ occurs $k$ times, the source dimensions at $t_*=m+M$ total at least $H(M)+kH(m)\ge N+k$, enough for all $k$ corrections. If $k\ge2$ copies of the minimum $m$ occur, there are $\binom{k}{2}$ corrections at $t_*=2m$. Now $kH(m)>(k-1)N$ by (1), and $k\le N-1$ since $kH(m-1)\le\sum_i h_i(t_*-1)<H(t_*-1)\le N$. Therefore
$$
          kH(m)-N\ge (k-2)N+1\ge\binom{k}{2}.
$$
In all cases the signed coefficient at $t_*$ is nonpositive, proving the claimed truncation.

## 4. Context

This numerical criterion can also be viewed through the classical relatively compressed algebra and linkage approach; see [Migliore–Miró-Roig–Nagel, Cor. 2.5, Conj. 2.9 and Remark 2.10](https://academicweb.nd.edu/~jmiglior/MMRN1.pdf#page=5). Compare [Trung, Theorem 4.6](https://arxiv.org/pdf/1803.04997#page=14), which imposes successive lower bounds on degrees of an initial sequence and treats at most $n+2$ forms. Some near-socle special cases are elementary or classical, for example [Migliore–Miró-Roig, Theorem 3.3 and its proof](https://arxiv.org/pdf/math/0205133#page=7). No exclusivity claim is made for all instances of (1).