# Failure of the fixed-ratio animal saddle prefactor

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r529.md). This is not peer review or formal verification.

A standalone high-density argument for triangular site percolation. This does **not** use the critical scaling profile, an arm exponent or a surface-tension asymptotic.

## 1. The proposed equivalent and the result

In [Stauffer, *Scaling theory of percolation clusters* (1979), §5.1, pp.52–54](https://courses.physics.ucsd.edu/2019/Spring/physics235/Stauffer.pdf#page=52), $n_s(p)$ counts $s$-clusters per site and $g_{st}$ counts connected sets of $s$ sites up to translation with $t$ distinct perimeter sites. In particular his (7), repeated on p.52, reads
$$
                       n_s(p)=\sum_t g_{st}p^s(1-p)^t.
$$
Here a perimeter site is any site outside the set adjacent to it, counted once, including sites in holes. Use the triangular lattice, $p_c=1/2$ and $a_c=(1-p_c)/p_c=1$. Put
$$
      a=t/s,\qquad p=1/(1+a),\qquad q=1-p,\qquad
                      \Lambda(a)=(1+a)^{1+a}/a^a .
$$
[Equation (45a), p.53](https://courses.physics.ucsd.edu/2019/Spring/physics235/Stauffer.pdf#page=53), is displayed as an equality from a Gaussian approximation, with width squared $s(1-p)/p^2$. On p. 54 it is described as a “presumably exact expression” for large animals with $0<a<a_c$; Stauffer credits his [1978 paper](https://doi.org/10.1007/BF01014304) for the earlier postulate. We test it as a **relative leading equivalent** at fixed ratio:
$$
             g_{st}\ \stackrel{?}{\sim}\
        \frac{n_s(p)\Lambda(a)^s}{\sqrt{2\pi s a(1+a)}}.           \tag{1}
$$
We are not disputing an exponential growth rate or an estimate only up to a ratio-dependent factor. The near-critical scaling statement (45b), in which $a$ tends to $a_c$, is separate.

**Theorem.** For all sufficiently small positive rational $a$ the ratio of the left to the right in (1), along the **exact** integer ray $t=as$, has lower limit at most
$$
                           C a^{-3} e^{-c/a}<1                     \tag{2}
$$
with absolute $c,C>0$. In particular (1) as a relative asymptotic is false.

For the open cluster of zero write $V$ for the size (possibly infinite) and $T$ for its perimeter when finite. Each translation class has exactly $s$ translates containing zero, so for $s\ge1$
$$
 \mathbb P_p(V=s)=s n_s(p),\qquad
 \mathbb P_p(V=s,T=t)=s g_{st}p^s q^t .
$$
Since $p^s q^{as}=\Lambda(a)^{-s}$, the tested ratio is
$$
                   \sqrt{2\pi s a(1+a)}\ \mathbb P_p(T=as\mid V=s). \tag{3}
$$
We will in fact bound the lower limit of the same conditional expression with $t$ rounded to a nearest integer to $as$ for any sufficiently small positive real $a$, with $p$ fixed by that $a$. Only the exact rays are needed for (2).

[Stauffer, §4.1, equations (29)–(32)](https://courses.physics.ucsd.edu/2019/Spring/physics235/Stauffer.pdf#page=36) already discusses a surface-scale perimeter excess above threshold. What is tested here is its consequence for the specific relative Gaussian prefactor in (45a).

The point of the proof is that the **exterior** part of the perimeter supplies a positive score $T-aV$ on the scale $\sqrt V$, not an error small against the Gaussian width $\sqrt{a(1+a)V}$. We detect this by weighted averaging, using local random choices that separately smooth $T$ and the residues of $V$. We do not claim convergence to a corrected prefactor.

## 2. Elementary geometry

Use lattice coordinates in the basis $1,e^{i\pi/3}$ with boxes in maximum norm. For a finite nonempty connected cluster fill its finite complementary components to obtain a hull $H$. Both $H$ and its complement are connected. Put
$$
 M=|H|,\quad I=\{v\in H:v\text{ neighbors }H^c\},\quad
 O=\{v\notin H:v\text{ neighbors }H\},\quad w=|I|,\quad b=|O|.
$$
The two boundary layers $I,O$ are each connected. Indeed in the hexagon representation the separating edges form one simple polygon: at each boundary corner exactly two boundary edges meet, and Jordan separation together with connectivity on both sides rules out a second cycle. Reading the tiles along either side gives a connected walk, since distinct tiles at a common corner are neighbors. Also
$$
                  w\le6b,\qquad M\le b^2 .                        \tag{4}
$$
Use layer adjacency for the first bound. For the second, each occupied row emits at least one distinct site of $O$, and likewise each column. The same argument gives $M\le w^2$ using the last occupied sites themselves. When $0\in H$, all of $O$ is within distance $b+1$ of zero since the coordinate projections are intervals.

We use the following elementary high-density facts. The number of connected sets of size $m$ with a vertex within distance $m+1$ of a specified site is at most $C_0^m$, by a depth-first walk of a spanning tree and the polynomial number of starts. For the origin cluster, all the sites in $I$ are open and all in $O$ are closed. Thus, writing $L=\log(1/q)$, for $q$ sufficiently small,
$$
      \mathbb P_p(0<V<\infty,\ b\ge u)\le
               \sum_{m\ge u} C_0^m q^m\le 2 e^{-Lu/2}.             \tag{5}
$$
In particular $\mathbb P_p(V=\infty)\ge 9/10$ for small enough $q$, by including the possibility $V=0$ when taking the complement.

Conversely for any finite connected $H$ containing zero with connected complement, force $I$ open and $O$ closed, leaving the remaining sites in $H$ independent at parameter $p$. Let $W$ be the set of open sites in $H$ connected to $I$, including $I$ itself, and $V_H=|W|$. The condition $0\in W$ is precisely what is needed for $H$ to be the actual origin-cluster hull, in addition to the forced layers: any path from its remaining sites to infinity has to meet $I$. In this case the cluster is $W$ and its full perimeter is
$$
          T_H=b+|\{v\in H\setminus W:v\text{ neighbors }W\}|.       \tag{6}
$$
We use $T_H$ for this quantity regardless of the origin condition. Thus to sum a nonnegative test over this hull one uses the factor $p^w q^b$ times the wired-interior expectation with $\mathbf1_{\{0\in W\}}$. There is no enumeration by nonunique enclosing contours.

## 3. A weight and a uniform interior bound

For integers $l\to\infty$ set
$$
 h_l(s)=\exp(100L\min(s/l,l)),\qquad
               Z_l=\mathbb E_p[h_l(V);\,0<V<\infty].
$$
We keep $q$ fixed and sufficiently small throughout the limit in $l$. Then
$$
                 Z_l\ge \tfrac12 e^{60Ll}.                          \tag{7}
$$
Indeed force the layer of radius $2l$ open and the next layer closed, costing at most $40l$ prescribed sites, each with probability at least $q$. Under the internal product law with open rim, every site of the box has probability at least $9/10$ to connect to the rim, by comparison with an unrestricted infinite path stopped at the rim. Hence with probability at least $1/2$ the wired component contains zero and has size at least $l^2$, by the expected number of sites missing and a union bound.

With $D=1000$, except for weighted mass $O(e^{-cLl}) Z_l$, we have
$$
           l^2/4\le V\le D^2 l^2,\qquad l/2\le b\le Dl .            \tag{8}
$$
Indeed the weight below the lower volume cutoff is at most $e^{25Ll}$, (5) bounds the large-$b$ part even with the maximum weight, and (4) gives the remaining bounds.

For a fixed hull let $\mathbb E_r^H$ refer to the wired-interior law at parameter $r\ge p$, leaving the weight $h_l$ fixed. Write $Z_H(r)=\mathbb E_r^H h_l(V_H)$. Then
$$
 \mathbb E_p^H[h_l(V_H);0\in W]\ge \tfrac9{10} Z_H(p),\qquad
          0\le\partial_r\log Z_H(r)\le C (L/l) M .                \tag{9}
$$
The first follows by Harris and the infinite-path lower bound at the origin. To prove the second, for each random site $v$ consider the two configurations differing only in its status, writing $V_+,V_-$ for the two sizes. In the closed version let $J_v$ be the component of $v$ in the set of **all** sites of $H$ not belonging to the wired open component, irrespective of color. Then
$$
       0\le h_l(V_+)-h_l(V_-)
                \le (100L/l)h_l(V_+)|J_v|,
$$
since newly connected sites lie in $J_v$. The size of $J_v$ is decreasing in all other bits. Its expectation is bounded by an absolute constant, uniformly in the hull and $r$. Indeed $J_v$ has connected complement: every other nonwired component neighbors the connected wired set, which includes $I$ and adjoins the exterior. The inner boundary of $J_v$ therefore forms a connected set, and is closed in color, since any neighbor outside $J_v$ of its sites belongs to the wired component. With boundary size $m$, the row and column argument gives $|J_v|\le m^2$ and the boundary lies within distance $m+1$ of $v$. Thus the expectation is bounded by $\sum_{m\ge1}m^2 C_0^m q^{m-1}$ since at most $v$ was forced closed in the interior. By Harris for opposite monotonicities and $\mathbb E_r^H h_l(V_+)\le Z_H(r)/r$, summing the single-site contributions to the derivative proves (9).

## 4. Exact arithmetic: residue weights and perimeter smoothing

Fix a positive integer $d_0$, eventually the denominator of $a$ in lowest terms. Thresholds for “sufficiently large $l$” can depend on $d_0,q$, but the constants in the following upper and lower bounds are absolute. We need
$$
 \mathbb E_p[h_l(V);\,0<V<\infty,\ d_0\mid V,\ \text{(8)}]
                              \ \ge\ \frac{Z_l}{2d_0},            \tag{10}
$$
and, for every hull with $b\le Dl$, $r$ satisfying $q/2\le1-r\le q$, and any integer target function $t(s)$,
$$
 \mathbb E_r^H[h_l(V_H);\, V_H\ge l^2/4,\ d_0\mid V_H,\
                  T_H=t(V_H)]
             \ \le\ \frac{C q^{-7/2}}{d_0 l}\,Z_H(r).              \tag{11}
$$
Here are elementary deferred-choice proofs.

**Volume trial.** Partition the lattice into $19$ by $19$ boxes, using centered coordinates $[-9,9]^2$. In a fresh box reached by an edge from the known connected sites, expose all sites other than its center. On success (all exposed sites open), keep the center unexamined. Otherwise reveal it. The probability of success is bounded below by an absolute constant at these parameters. All open sites in a successful box attach in either case, the two possibilities differ by one site, and no exterior connections change.

In the full plane, reveal the initial box of zero in full, then examine fresh boxes as above when they neighbor a known origin-connected site. After each step recompute all known connections through examined boxes, using a fixed deterministic order of available boxes. Hidden center choices do not affect the future examinations. Stop when no box is available. For finite positive $V$ this procedure stops after examining finitely many boxes, since every examined box touches or meets the cluster. Conversely a stopped record gives the finite cluster up to the choices. Conditional on such a record the number of additional sites is a binomial random variable with the number $N$ of successes and parameter $p$. This follows from product law, since the record uses no hidden statuses.

If $l^2/4\le V<\infty$, at least $l^2/(4\cdot19^2)-1$ fresh boxes have had to be examined. Except at unconditional cost $C e^{-cl^2}$ this gives $N\ge c l^2$ by the binomial lower tail: take a stream of independent fresh boxes, continued if necessary after stopping. Even multiplied by $\max h_l=e^{100Ll}$ the error is negligible.

**Residues of a shifted binomial.** For fixed $q,d_0$, $1-r\in[q/2,q]$, $N\ge c l^2$, and $J\sim{\rm Bin}(N,r)$, for every nonnegative integer $z$,
$$
     \mathbb E[h_l(z+J);\,d_0\mid(z+J)]
                     =\frac{1+o(1)}{d_0}\mathbb E h_l(z+J),       \tag{12}
$$
uniformly as $l\to\infty$. Indeed outside $|J-Nr|\le N^{7/8}$ the weighted mass is at most $2 e^{100Ll-cN^{3/4}}=o(1)$. On consecutive blocks of length $d_0$ meeting the central range the ratios of adjacent binomial probabilities are $1+o(1)$ by the exact binomial formula, and adjacent weight ratios lie between $1$ and $e^{100L/l}$. Partition into full blocks, ignoring any final incomplete one far from the central range. This proves (12), since the expected weight is at least one. Applying (12) to the full-plane stopped records and subtracting the negligible exceptional mass and the mass violating (8) proves (10).

**Perimeter trial.** On the wired hull, first examine every box meeting $I$, within $H$. This leaves only full interior boxes to examine: a box meeting both $H$ and its exterior necessarily meets $I$. At most $w\le 6Dl$ initial boxes have been used. Now examine fresh boxes when they touch known wired sites, as above, alternating volume trials and perimeter trials. In a perimeter trial reveal the whole box except that the following two patterns are reported as one success, the choice kept hidden: all sites open except either the seven sites $(i,0)$ for $i=-6,-4,\ldots,6$, or the center and its six nearest neighbors. In either case the rim is open and all open sites are connected to it. For the first pattern one can go vertically away from the central row; for the second increase graph norm $\max(|i|,|j|,|i+j|)$ until reaching the rim. These patterns have the same volume but contribute seven and six to the perimeter (6), respectively. They are equally likely and the success probability is at least $c q^7$. A volume trial instead keeps a Bernoulli site as before, with parameter $r$.

Thus the hidden volume bits and the independent fair perimeter bits are mutually independent conditional on the exterior record. This record specifies only the success or failure and the necessary exposed sites, not any hidden statuses. The initial origin membership condition is **not imposed** in (11), so the possibility of a hidden origin does not alter the law. The full wired set size is a known number plus the sum of the volume bits. After those are given, its perimeter is a known number plus the sum of the fair bits.

On $V_H\ge l^2/4$ at least $c l^2$ fresh boxes are needed for $l$ sufficiently large, even after allowing for all initial boxes. By the same independent-stream comparison, except at probability $C e^{-c q^7 l^2}$ the numbers of successful volume and perimeter trials are at least $c l^2$ and $c q^7 l^2$, respectively. On records with these many successes, conditional on the volume bits, the probability of any prescribed perimeter is at most $C q^{-7/2}/l$ by the largest atom of a fair binomial. Drop the volume lower cutoff now and use (12) on the volume bits. The exceptional error times $e^{100Ll}$ is negligible even compared to $1/(d_0 l)$. This proves (11). The same pattern constructions are used for a critical-window local limit in [ANIMALS](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/percolation-polar-sets/ANIMALS.md); that limit is not used here.

## 5. High-density shift

Fix any integer $t(s)$ within one unit of $as$. For a hull satisfying $l/2\le b\le Dl$, write $\mathcal D$ for the event in (11). For $u>0$ let
$$
         p'=1-qe^{-u},\qquad
         A(u)=a u-\log(1+a(1-e^{-u})).
$$
The exact change of measure on wired clusters gives
$$
 \mathbb E_p^H[h_l(V_H)\mathbf1_{\mathcal D}e^{-u(T_H-aV_H)}]
   = e^{-u(b-aw)}\mathbb E_{p'}^H
         [h_l(V_H)\mathbf1_{\mathcal D}e^{A(u)(V_H-w)}].           \tag{13}
$$
Indeed a specified wired cluster of size $v$ and perimeter $t$ has interior probability $p^{v-w}q^{t-b}$: the unforced sites of that cluster must be open, its distinct inside-hull neighbors closed, and everything else is immaterial. This proves (13), including its boundary factor.

For small $a$, $b-aw\ge b/2$, and $0\le A(u)\le C a u^2$ for $0\le u\le1$ by Taylor's theorem. Take $u=\epsilon/(a l)$, with $\epsilon>0$ a small absolute constant and $l$ sufficiently large, so $q/2\le 1-p'\le q$. We have $M\le D^2l^2$, $p'-p\le qu$, and the left exponential in (13) is at least $e^{-u}$ on $\mathcal D$. By (9) and (11),
$$
 \begin{aligned}
 \frac{\mathbb E_p^H[h_l(V_H);\mathcal D]}{Z_H(p)}
   &\le \frac{Cq^{-7/2}}{d_0 l}
              \exp\{u-ub/2+C a u^2M+C(L/l)Mqu\}\\
   &\le \frac{Cq^{-7/2}}{d_0 l}
              \exp\{1-\epsilon/(4a)+C_D\epsilon^2/a+C_D L\epsilon\}\\
   &\le \frac{Cq^{-7/2}}{d_0 l}e^{-c/a}.                           \tag{14}
 \end{aligned}
$$
Choose $\epsilon$ first, then $a$ small enough, using $a\log(1/q)\to0$. For the numerator we may add the condition $0\in W$ by monotonicity of integration of nonnegative functions; for the denominator doing so costs at most the constant in (9). Multiply by $p^w q^b$ and sum over all possible good hulls. By the exact decomposition in §2, and (8) for the exceptional hulls, this proves
$$
 \mathbb E_p[h_l(V);\,0<V<\infty,\ d_0\mid V,\ T=t(V)]
       \le \left(\frac{C q^{-7/2}e^{-c/a}}{d_0 l}
                            +O(e^{-cLl})\right) Z_l .               \tag{15}
$$

## 6. From weighted averages to the exact ray

The weights of the sizes $s$ divisible by $d_0$ in $[l^2/4,D^2l^2]$, namely $h_l(s)\mathbb P_p(V=s)$, sum to at least $Z_l/(2d_0)$ by (10). Thus by (15) some such $s$ has conditional probability of $T=t(s)$ at most $C q^{-7/2}e^{-c/a}/l$ for all sufficiently large $l$. These sizes diverge. Multiplying by $\sqrt{2\pi s a(1+a)}$ gives (2), since $q=a/(1+a)$. For rational $a$ take $d_0$ to be its denominator and $t(s)$ the nearest integer, which is exactly $as$ on the selected sizes. Taking $d_0=1$ gives the rounded version for arbitrary small real $a$. This completes the counterexample to (1).
