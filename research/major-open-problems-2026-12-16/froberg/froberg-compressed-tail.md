# An apolar proof of the complete-intersection terminal criterion

**Status.** This is an alternative proof of the full-series part of [the earlier terminal mixed-degree theorem](froberg-ci-terminal.md), Theorem 1. Its inequality is the same condition by Hilbert-function symmetry. It is not a new range or a separate ranked entry.

Let $S$ be a polynomial ring in $n\ge3$ variables over a characteristic-zero field. Fix $d_1,\dots,d_{n-1}\ge2$, and write
$$
     N=\prod_{i=1}^{n-1}d_i,\qquad
     H(q)=[z^q]\frac{\prod_{i=1}^{n-1}(1-z^{d_i})}{(1-z)^n}
$$
with $H(q)=0$ for negative integers. This is the cumulative Hilbert function of the coefficient polynomial $\prod_{i=1}^{n-1}(1+\cdots+z^{d_i-1})$. Let $m\ge2$ and let $E_1,\dots,E_b\ge m$ be any finite list.

**Theorem.** If
$$
                 \sum_{j=1}^b (N-H(E_j))<H(m),                  \tag{1}
$$
then general forms of degrees $d_1,\dots,d_{n-1},m,E_1,\dots,E_b$ have quotient Hilbert series
$$
     \left[\frac{\prod_i(1-z^{d_i})(1-z^m)\prod_j(1-z^{E_j})}{(1-z)^n}\right]_+ .
$$
Here $[\,]_+$ truncates at the first nonpositive coefficient. There is no restriction on pair sums of degrees. In particular this is a full-series result for arbitrary numbers of sufficiently high-degree extra generators, including the case $b=2$; it does not treat arbitrary degree lists.

For example, take $n=6$, $d_i=m=d$, $b=2$ and $E_1,E_2\ge\lceil 4.15d\rceil$. For all sufficiently large $d$, the theorem applies. Indeed, setting $\sigma=\sum_i(d_i-1)+m-1$, symmetry gives $N-H(E)=H(\sigma-m-E)$. Here $\sigma-m-E\le0.85d-6$, and the limiting ratio of the two deficits to $H(d)$ is at most $2(0.85)^5<1$.

## 1. Uniform evaluations on the initial complete intersection

We can extend the ground field in proving generic ranks. Take the first $n-1$ equations as a general reduced complete intersection of $N$ points in projective $(n-1)$-space, with homogeneous coordinate ring $R$. The equations are a regular sequence; their ideal is saturated since $R$ is Cohen–Macaulay of positive dimension. Thus $H(q)=\dim R_q$, and, after choosing representatives of the points, evaluations identify $R_q$ with an $H(q)$-dimensional subspace of the $N$ coordinates. Every subset of $l$ point evaluations has rank $\min(l,H(q))$.

For the last assertion one can work directly at the geometric generic hyperplane section. The first $n-2$ general equations cut out a smooth integral curve by Bertini. The last equation is a general hyperplane section of its degree-$d_{n-1}$ Veronese embedding inside its linear span. By the classical uniform position theorem in the form of the full symmetric sectional Galois group in characteristic zero (see [Kadets, Proposition 1.1](https://arxiv.org/pdf/1809.07293#page=1)), the Galois action permutes these $N$ points as the full symmetric group. Evaluation ranks in **each original degree** are invariant under this action: the curve, Veronese map and inverse on its image are defined over the base before taking the generic hyperplane, and changing homogeneous representatives merely rescales the rows. A rank-$H(q)$ subset exists because all evaluations have that rank, so every subset of that size works. The other sizes follow. This argument does not require the original degree to be a multiple of the Veronese degree.

Put $\sigma=\sum_i(d_i-1)+m-1$. We can ignore $E_j>\sigma$: a complete intersection with the extra degree $m$ already vanishes above $\sigma$, and those factors do not affect earlier coefficients. If the remaining list is empty the assertion is standard. Otherwise set $A_j=\sigma-E_j$. The palindromic coefficient polynomial defining the cumulative function $H$ has degree $\sigma-m+1$, so
$$
         \sum_j H(A_j-m)=\sum_j(N-H(E_j))<H(m).              \tag{2}
$$
In particular $A_j-m<m$ for all $j$, by monotonicity of $H$.

## 2. Simultaneous compression and the common equation

Choose functionals $U_j\in R_{A_j}^*$ and set
$$
 T_w:\bigoplus_j R_{A_j-w}\longrightarrow R_w^*,\qquad
       (g_j)\longmapsto\left(h\mapsto\sum_j U_j(g_j h)\right).
$$
Negative-degree spaces are zero. For general $U_j$ the rank is
$$
                \min\big(H(w),\ \sum_j H(A_j-w)\big)
                   \qquad(0\le w\le m).                     \tag{3}
$$
Indeed, for each fixed $w$ distribute that many distinct points into disjoint sets of sizes at most $H(A_j-w)$ assigned to the respective indices. Choose $U_j$ to be the sum of evaluations on its assigned set. The inputs can independently prescribe every coefficient on these sets by §1, and the total set is independent on $R_w$. This witnesses the rank, hence a nonempty open condition for each $w$.

Moreover at $w=m$ the image contains none of the individual point evaluations. This too holds generically: by (2), when constructing the witness for a specified point, there are enough points to avoid it, and its addition to the selected set is still independent on $R_m$. The augmented matrix has rank one larger, an open condition. Intersect these finitely many nonempty open sets in the same affine parameter space.

Choose $f\in R_m$ annihilating the image of $T_m$ and nonzero at every point. Such an $f$ exists: its permitted subspace is contained in none of the finitely many point hyperplanes. Consequently $f$ is a nonzerodivisor, and $C=R/(f)$ is an Artinian complete intersection with socle degree $\sigma$ and
$$
           H_C(w)=H(w)-H(w-m).
$$
Each $U_j$ descends to $C_{A_j}^*$ since $U_j(fR_{A_j-m})=0$. Via the perfect Gorenstein multiplication pairing of $C$, choose $F_j\in C_{E_j}$ corresponding to $U_j$.

## 3. Multiplication and the first zero

For $t=\sigma-w$ consider
$$
      M_t:\bigoplus_j C_{t-E_j}\longrightarrow C_t,\qquad
          (g_j)\longmapsto\sum_j F_jg_j .
$$
By the pairing, $T_w$ is obtained from $M_t$ by the surjections from $R$ on its sources and by the inclusion of $C_w^*$ into $R_w^*$ on its target. The two maps have equal rank.

At $w=m$ the sources are untruncated, since $A_j-m<m$, and (2)–(3) give injectivity, even if the target has exactly the source dimension. For $w>m$ injectivity follows as well: any nonzero kernel tuple would give one at $m$ on multiplying by a power of a linear form nonvanishing at every point. It could not become zero, since throughout this multiplication the source degrees are $<m$ and the linear form is regular in $R$.

For $w<m$ the target has dimension $H(w)$. If any source degree $A_j-w$ is at least $m$, (3) gives surjectivity by monotonicity of $H$, regardless of truncation in the source. Otherwise all sources are untruncated, and (3) is exactly the maximal-rank formula. This proves maximal rank throughout; for completeness we check carefully that it implies the asserted truncation.

Let $t_*$ be the first degree with zero quotient. It occurs by degree $\sigma$, since at $w=0$ at least one $A_j\ge0$ and (3) gives full target. The following argument does not require the injections for $w>m$ to be strict in dimension.

For **every** $t<t_*$, one has $t-E_j<m$ for all $j$: this holds for $w\ge m$ by (2), and for $w<m$ by the preceding surjectivity test. Thus no pair or higher correction from the $E_j$ occurs, because $E_j\ge m$. The quotient dimension equals $H_C(t)-\sum_j H_C(t-E_j)$ by injectivity, precisely the signed coefficient.

At $t=t_*$ all source degrees are at most $m$ by increasing the preceding degree by one. If all are $<m$, there are again no pair corrections, and surjectivity gives a nonpositive signed coefficient. Otherwise let $k\ge1$ count the source degrees equal to $m$, necessarily those at the smallest $E_j$. Here $w=\sigma-t_*<m$, and for each such index $A_j-m=w$. Consequently
$$
     H_C(m)=H(m)-1\ge\sum_j H(A_j-m)\ge k H(w)
$$
by (2). The only possible pair corrections come from two of these $k$ indices if their degree is $m$ (then $t_*=2m$); each contributes one. No triple can occur. The signed coefficient is bounded above by
$$
           (1-k^2)H(w)+\binom{k}{2}\le0 .
$$
This verifies exact agreement through the first truncation, and a standard graded quotient remains zero thereafter.

Finally all general first $n$ forms are a complete intersection with the same Hilbert function $H_C$. For each $t<t_*$ the elementary subtraction of source dimensions gives the signed coefficient as a lower bound for these quotients. The construction attains the bound and attains zero at $t_*$. Openness of the necessary finitely many ranks yields the generic result.

## 4. Context

This is a numerical sufficient range for the classical compressed-algebra and liaison approach, not a claim that the approach itself is new. See [Migliore–Miró-Roig–Nagel, §§2, Cor. 2.5, Conj. 2.9 and Remark 2.10](https://academicweb.nd.edu/~jmiglior/MMRN1.pdf#page=5) for the relationship between relatively compressed algebras and the corresponding Fröberg problem. Here the explicit inequality (1) allows the degree-$m$ member of a complete intersection to be chosen **after** simultaneous compression on its reduced point section, without losing regularity. Compare also [Trung, Theorem 4.6](https://arxiv.org/pdf/1803.04997), which imposes successive lower bounds on degrees of an initial sequence and treats at most $n+2$ forms. No exclusivity claim is made for all instances in this range.
