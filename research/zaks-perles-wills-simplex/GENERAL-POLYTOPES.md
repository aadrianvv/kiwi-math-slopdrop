# General lattice polytopes: the Sylvester scale up to a factorial

**Priority correction (14 December 2026).** [Liu–Tang–Tao–Zhang posted manuscripts on 20 November 2026](https://github.com/Jinlong-Tang/Zaks-Perles-Wills-Volume-Conjecture/commit/0164bcae0ed695328af3c55733c514e9c6a90724), predating this research branch. Their lattice-simplex manuscript states the same sharp bound and equality classification in dimensions $d\ge4$, and their general-polytope manuscript states the exact bound and rigidity for arbitrary lattice polytopes. This file is retained as an independent comparison draft, **not counted as a novel result**. This notice concerns the overlap of statements, not an external validation of either proof.

Research draft. Here $\operatorname{vol}_d$ is ordinary **Lebesgue** volume for the lattice $\mathbb Z^d$, not normalized volume. Put $s_1=2$, $L_0=1$, $L_i=s_1\cdots s_i$, $s_{i+1}=1+L_i$.

**Theorem.** There is an absolute constant $C$ such that every full-dimensional lattice polytope $P\subset\mathbb R^d$ with $k\ge1$ interior lattice points satisfies
$
             \operatorname{vol}_d P\ \le\ C(k+1)(s_d-1)^2 .              \tag{1}
$
In particular, writing $p(d,k)$ for the maximum Lebesgue volume,
$
 { (k+1)(s_d-1)^2\over d!}\ \le\ p(d,k)\
                    \le C(k+1)(s_d-1)^2\qquad (d\ge 3).
$
The lower bound is the Zaks–Perles–Wills simplex. This leaves an upper-to-lower ratio of at most $C d!$, **not** a proof of the sharp polytope conjecture. Equivalently, the normalized volume bound is $C d!(k+1)(s_d-1)^2$.

For comparison [Averkov–Krümpelmann–Nill, Theorem 1.4(b)](https://arxiv.org/pdf/1710.08646) gives $k[d(2d+1)(s_{2d+1}-1)]^d$ for general polytopes. Their Conjecture 1.1 and [Balletti–Kasprzyk, Conjecture 1.5](https://arxiv.org/pdf/1612.08918) state the sharp target. The argument here is independent of the [sharp simplex bound](PROOF.md). It uses the classical barycentric jump argument in a directional form, with the point representing the desired direction allowed to be irrational. That freedom permits repeated projection onto integer coordinates followed by passage to the best *real* fiber.

In particular, uniformly in $k\ge1$,
$
 \log\!\big(p(d,k)/(k+1)\big)=2\log L_{d-1}+O(d\log(d+1)).
$
Thus $2^{-d}\log(p(d,k)/(k+1))$ tends to the strictly positive Sylvester constant
$\lim_{j\to\infty}2^{-j}\log L_j$: this limit exists because $L_{j+1}=L_j^2(1+1/L_j)$ and the increments of the scaled logarithms are summable.

## 1. One direction at a time

**Lemma 1.** Suppose $Q$ is a full-dimensional lattice polytope in $\mathbb R^m$ with an interior lattice point. For **each** $a\in Q$ there exist $x\in\operatorname{int}Q\cap\mathbb Z^m$, $y\in Q$, and $\lambda\in[1/L_m,1]$ with
$
                       x=\lambda a+(1-\lambda)y .
$
The point $x$ may depend on $a$. The bound is sharp: in $\operatorname{conv}(0,s_1e_1,\ldots,s_me_m)$, take $a=0$. The only interior lattice point has all coordinates one and the largest possible $\lambda$ is $1/L_m$.

**Proof.** The claim in dimension zero has its evident meaning. Otherwise maximize $\lambda$ over all such representations without the lower bound. The maximum exists by finiteness and compactness and is positive by interiority. If it is below one, the residual $y$ lies on the boundary, so by Carathéodory in a proper face we can write
$
                x=\lambda a+\sum_{i=1}^{t}\beta_i v_i,
      \qquad t\le m,\quad \beta_1\ge\cdots\ge\beta_t>0,
      \quad \sum_i\beta_i=1-\lambda
$
with integral vertices $v_i$. For each $j\le t$,
$
                      \prod_{i=1}^j\beta_i\le1-\sum_{i=1}^j\beta_i.       \tag{2}
$
Indeed the map $z\mapsto (z_i-b\beta_i)_{i\le j}$, $b=\sum_{i\le j}z_i$, has determinant $1-\sum_{i\le j}\beta_i$. A violation gives by Minkowski's theorem a nonzero $z\in\mathbb Z^j$ with $|z_i-b\beta_i|<\beta_i$. Since each $\beta_i<1$, $b\ne0$; change the sign to ensure $b>0$. Then
$
                       x'=(1+b)x-\sum_{i\le j}z_i v_i
$
is integral and has positive convex coefficients on the same list $a,v_1,\ldots,v_t$, with coefficient $(1+b)\lambda$ at $a$. It is interior, since a supporting plane through $x'$ would contain this whole list and hence $x$. This contradicts maximality. No integrality of $a$ was used.

It follows that $\sum_{i\le j}\beta_i\le\sum_{i\le j}1/s_i=1-1/L_j$. Indeed, at a first violation every sum of the smallest entries of the length-$j$ list of $\beta_i$'s is at least the corresponding sum for $(1/s_1,\ldots,1/s_j)$. Increasing concavity of $\log$ (weak supermajorization) gives $\prod_{i\le j}\beta_i\ge1/L_j$, contradicting (2). Thus $\lambda\ge1/L_t\ge1/L_m$. $\square$

## 2. Passing from a real fiber to an integral one

For a full-dimensional convex body $K$ in $\mathbb R^p$, write $\mu(K)$ for the covering radius: the least $b>0$ with $bK+\mathbb Z^p=\mathbb R^p$. It is translation invariant and the least such value is attained, by compactness modulo the lattice.

Work in any unimodular coordinates on $P$. After fixing $m$ real coordinates $a$ let $K\subset\mathbb R^p$, $p=d-m$, be the resulting fiber, assumed full-dimensional. It need not be a lattice polytope, and $a$ need not be integral. Project the **original** $P$ to its first $m$ coordinates, obtaining the lattice polytope $Q$. This projection has an interior lattice point because a surjective linear map is open and $P$ has an interior lattice point. In particular we never assume that an arbitrary real section has a lattice point.

Apply Lemma 1 to $a$ in $Q$. By lifting $y$ to $P$ and using convexity, the fiber over $x\in\operatorname{int}Q\cap\mathbb Z^m$ contains a translate of $\lambda K$, $\lambda\ge1/L_m$. Every point interior to that translated body is interior to $P$ in the full space: a supporting functional there would have to vanish in the fiber directions and hence support $Q$ at $x$. Therefore the interior of this translate contains at most $k$ lattice points of $\mathbb Z^p$.

If $p=1$, counting in the open interval yields
$
                            \operatorname{vol}_1 K\le(k+1)L_m.           \tag{3}
$
If $p\ge2$ and $\mu(K)<1/L_m$, we have
$
                k\ge (1/L_m-\mu(K))^p\operatorname{vol}_p K .           \tag{4}
$
Indeed take a measurable fundamental domain $D\subset\mu(K)K$ by choosing one representative of each lattice class (partition the unit cube using the finitely many relevant translates). For any translate vector $v$, each point $w\in v+(\lambda-\mu(K))\operatorname{int}K$ satisfies $w+f\in\mathbb Z^p$ for some $f\in D$. This lattice point belongs to $v+\lambda\operatorname{int}K$ by convexity. Hence the smaller open body is covered by translates of $-D$ based at interior lattice points of the larger one. Take the translate from the preceding paragraph and compare volumes.

## 3. A projection estimate from successive sections

The following argument is elementary; we record it to keep constants independent of the ambient dimension when few coordinates are projected out.

Let $K\subset\mathbb R^p$ be any full-dimensional convex body, with no rationality assumption. Recursively choose a primitive integer functional of minimum width $W_j$ on the current body, use it as the first remaining coordinate by a unimodular change of the remaining coordinates, and take the section halfway between its extreme values. Begin with $K$ for $j=1$; write $K_j$ for the body after $j$ sections. Minimum width is attained since a full-dimensional body contains a ball; the sections are full-dimensional in their remaining spaces. Then
$
          \mu(K)\le\sum_{j=1}^p1/W_j,\qquad
          W_{j+1}\ge W_j/4 .                                           \tag{5}
$
For the first assertion the covering radius before a section is at most $1/W_j+\mu(K_j)$, setting the radius in zero dimensions to zero. At scale $1/W_j$ one can match the first coordinate modulo one, allowing for the fixed first coordinate of the scaled midpoint section at scale $\mu(K_j)$. Then use that scaled section to match all remaining coordinates modulo integers. The two summands lie in a copy of the preceding body scaled by the sum of the scales, by convexity.

To prove the second assertion, write coordinates $(t,z)$ before the section and take any nonzero integral linear functional $b$ on the $z$-space. Its width in the $t$-section is a nonnegative concave function of $t$, so its maximum is at most twice its midpoint value. There is a real $\rho$ such that the width of $b(z)+\rho t$ on the whole preceding body is precisely this maximum. Indeed, the maximum equals the largest value of $b(z)$ on the $t=0$ slice of the difference body. The concave upper envelope of $b(z)$ in that difference body has a supporting line at the interior parameter $0$; the negative of its slope works. Round $\rho$ to an integer, increasing width by at most $W_j/2$. Minimality of $W_j$ now implies that $b$ has midpoint width at least $W_j/4$. This proves (5).

For projection $\pi_t$ to the first $t$ coordinates of this flag, $1\le t\le p$, we also have
$
        \operatorname{vol}_t(\pi_tK)
            \le\prod_{j=1}^{t}2^{j-1}W_j
            \le 2^{3t(t-1)/2} W_t^t .                                 \tag{6}
$
Indeed the real extension just proved (which works equally for a real functional) extends the $j$-th axis functional backwards through the earlier sections, multiplying its width by at most two at each extension. The result is the $j$-th coordinate plus a real linear combination of earlier coordinates. This triangular shear has determinant one on the projection, so bounding the sheared image by its coordinate box gives the first inequality. The second follows from $W_j\le4^{t-j}W_t$.

## 4. Restarting at a largest section

We prove
$
           \operatorname{vol}_d P\le C_0(k+1)\prod_{j=0}^{d-1}L_j        \tag{7}
$
with absolute $C_0$. At each stage we have fixed $m$ coordinates as in Section 2; let $K$ be the current real fiber of dimension $p=d-m$. Start with $m=0,\ K=P$. Charge each projected block of $t$ coordinates against $\prod_{j=0}^{t-1}L_{m+j}$, and any final fiber against the rest of the product. Put
$
                         \epsilon_m=(m+2)^{-2}.
$
In dimension zero stop with volume one. In dimension one stop by (3). For $p\ge2$ there are three possibilities.

* If $\mu(K)\le(1-\epsilon_m)/L_m$, stop by (4) with
  $
                          \operatorname{vol}_p K\le k(L_m/\epsilon_m)^p .
  $
* Otherwise form the flag of Section 3 on $K$. If $1/W_1>(1-2\epsilon_m)/L_m$, project its first coordinate. The length is at most $L_m/(1-2\epsilon_m)$.
* In the remaining case (5) gives $\sum_{j=2}^p1/W_j>\epsilon_m/L_m$. Since $\sum_{t=2}^\infty1/[t(t-1)]=1$, some $2\le t\le p$ satisfies $W_t<t(t-1)L_m/\epsilon_m$. Project the first $t$ coordinates. By (6), the projected volume is at most
  $
                  2^{3t(t-1)/2}\,[t(t-1)L_m/\epsilon_m]^t.               \tag{8}
  $

In both projection cases Fubini bounds the current volume by the projected volume times the largest fiber volume. This largest fiber exists by compactness and upper semicontinuity of section volume (or use limits of maximizing sections); it has full dimension in its remaining space since the current body has interior. **Restart at this largest fiber**, not necessarily at the midpoint sections used to select the projection. Unimodular changes of the remaining coordinates extend by the identity on the earlier ones. Thus every new fiber is still a real fiber of the original polytope to which Section 2 applies.

To check the total charge, the product of all singleton excess factors is at most
$
                       \prod_{m\ge0}(1-2\epsilon_m)^{-1}<\infty .
$
For blocks of length $t\ge2$, including termination by (4) with $t=p$, the charge divided by the allotted product, after factoring out $k$ in the termination case, is at most
$
           { 2^{3t(t-1)/2}\,[t(t-1)(m+2)^2]^t
                        \over \prod_{j=1}^{t-1}(L_{m+j}/L_m)} .
$
Put $N=m+t$. The numerator is at most $2^{6N^2}$, since $m+2,t\le N$. The last factor in the denominator alone is at least $2^{2^{N-3}}$: indeed $L_{N-1}\ge L_{N-2}^2$, $L_m\le L_{N-2}$, and $L_j\ge2^{2^{j-1}}$ for $j\ge1$; for $N=2$ use $L_1/L_0=2$ directly. Each endpoint $N$ occurs at most once. Thus a valid absolute $C_0$ is
$
              \prod_{m\ge0}(1-2\epsilon_m)^{-1}
                  \prod_{N\ge2}\max\{1,\,2^{6N^2-2^{N-3}}\},
$
where the second product has only finitely many nonunit factors. No attempt is made to optimize this coarse constant. This proves (7). Finally
$
             \prod_{j=0}^{d-1} L_j=\prod_{i=1}^{d}(s_i-1)
               < L_d=L_{d-1}(L_{d-1}+1)\le2L_{d-1}^2,
$
giving (1) with $C=2C_0$. $\square$
