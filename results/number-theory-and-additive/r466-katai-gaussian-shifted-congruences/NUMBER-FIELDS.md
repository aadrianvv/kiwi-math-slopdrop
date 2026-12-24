# The number-field version of shifted additive congruences

Proposed proof. See the [scope and literature review](../../../review/reports/r466.md). This is an extension of the [Gaussian argument](PROOF.md), not an additional question attributed to Kátai and van Rossum-Wijsmuller.

## 1. Result

Let $K$ be a number field of degree $n\ge2$ with integer ring $\mathcal O$. No class-number or unit-rank condition is imposed. Write $v_{\mathfrak p}$ for the integral valuation at a prime ideal. A function on $\mathcal O\setminus\{0\}$ with values in an abelian group $A$ is additive if $F(xy)=F(x)+F(y)$ when $(x)+(y)=\mathcal O$.

**Theorem.** Fix a nonzero $\beta\in\mathcal O$, an integer $r\ge1$ and additive functions $F_0,\ldots,F_{r-1}$. Suppose
$$
 \sum_{j=0}^{r-1}F_j(z+j\beta)=c
$$
for all but finitely many $z\in\mathcal O$, excluding points where any argument is zero. Put
$$
 S=\{\mathfrak p:\mathfrak p\mid(\beta)
       \ \text{or }\mathfrak p\text{ lies over a rational prime }p\le r\}.
$$
Then
$$
 F_j(z)=\sum_{\mathfrak p\in S} f_{j,\mathfrak p}(v_{\mathfrak p}(z)),
 \qquad f_{j,\mathfrak p}(0)=0,                                      \tag{1}
$$
where $f_{j,\mathfrak p}(v)$ is constant for $v>\max_{1\le m<r}v_{\mathfrak p}(\beta m)$ (empty maximum 0). In particular all $F_j$ are periodic modulo a common nonzero ideal. If the functions are completely additive, they are all zero.

This is also a finite local test: after (1) with the stated stabilization, the identity need only be checked on the finitely many simultaneous residue classes modulo the product of the prime powers with exponents one above these maxima. Each class has infinitely many representatives away from the exceptional points.

The degree restriction matters with both signs allowed. Over $\mathbb Z$, the negative-sign indicator into $\mathbb Z/2$ is completely additive and has equal values at $x$ and $x+1$ away from $0,-1$.

## 2. A local defect lemma

We first dispense with unique factorization of elements. Write
$$
 D(x,y)=F(xy)-F(x)-F(y).
$$
Then there are functions $D_{\mathfrak p}$, zero if either argument is zero, such that
$$
 D(x,y)=\sum_{\mathfrak p} D_{\mathfrak p}(v_{\mathfrak p}(x),v_{\mathfrak p}(y)).
                                                                    \tag{2}
$$
Indeed, for fixed $y$, $D(x,y)$ is unchanged when $x$ is replaced by $x'$ with the same valuations at all primes dividing $(y)$. First suppose the prime divisors of $(x)$ and $(x')$ outside $(y)$ are disjoint. Choose $u$ whose valuations at every prime dividing $(xx'y)$ are the maxima of the corresponding valuations of $x,x'$. This uses CRT, specifying each finite exact valuation $v$ modulo $\mathfrak p^{v+1}$. Then $u/x,u/x'$ are integral and coprime to $xy,x'y$, respectively, so $D(x,y)=D(u,y)=D(x',y)$. In general insert an intermediate $x''$ with the prescribed valuations over $(y)$ and valuation zero at all other primes of $(xx')$. The same invariance holds with the arguments reversed.

If $x,y$ share just one prime $\mathfrak p$, this proves dependence only on the two positive valuations there: compare any two pairs by first replacing the first argument of each by a common element meeting both second arguments only at $\mathfrak p$, then compare the second arguments. This defines $D_{\mathfrak p}$. In general, replace $x$ by a product of pairwise coprime $x_{\mathfrak p}$ indexed by the common primes, each meeting $y$ at just that prime with the prescribed valuation, again by successive CRT. The identity
$$
 D(ab,y)=D(a,y)+D(b,ay)-D(a,b)
$$
and invariance $D(b,ay)=D(b,y)$ when $a,b$ are coprime give (2).

In the same identity, take three elements each with a prescribed valuation at $\mathfrak p$ and with pairwise disjoint prime support elsewhere. It follows that $D_{\mathfrak p}$ satisfies the symmetric cocycle identity on $\mathbb N_0$. Thus, putting $e_{\mathfrak p}(0)=0$ and
$$
 e_{\mathfrak p}(v+1)-e_{\mathfrak p}(v)=D_{\mathfrak p}(v,1),
$$
induction on $w$ gives
$$
 D_{\mathfrak p}(v,w)=e_{\mathfrak p}(v+w)-e_{\mathfrak p}(v)-e_{\mathfrak p}(w).
$$
Consequently
$$
 F(z)=C(z)+\sum_{\mathfrak p}e_{\mathfrak p}(v_{\mathfrak p}(z))
                                                                    \tag{3}
$$
with $C$ completely additive. Only finitely many terms are nonzero at each argument.

It suffices to prove (1) for $\beta=1$. Indeed the functions
$$
 F_j'(z)=F_j(\beta z)-F_j(\beta)=F_j(z)+D_j(\beta,z)
$$
are additive by (2), since at any prime ideal at most one of two coprime arguments has positive valuation, and satisfy such an identity with a possibly different constant, by taking arguments $z$ in the original identity divisible by $\beta$. Subtracting (2) from (1) for $F_j'$ gives (1) for $F_j$ with the stated $S$, initially without the stabilization conclusion. But for any fixed $\mathfrak p\in S$ the sum of the local contributions from $z+j\beta$ must be constant over all patterns of finite exact valuations, by CRT and avoidance of the finitely many exceptions. If $v_{\mathfrak p}(z+j\beta)$ exceeds the stated maximum, every other valuation equals $v_{\mathfrak p}((\ell-j)\beta)$ independently of it. This proves stabilization. For a completely additive $F_j$, taking $z$ with any prescribed valuation at one support prime and zero at the others gives $f_{j,\mathfrak p}(v)=v f_{j,\mathfrak p}(1)$ by taking powers of an element with valuation 1. Stabilization then forces zero.

## 3. Differences in density, for step one

From now on take $\beta=1$. Write $\Delta_a f(z)=f(z+a)-f(z)$, $\Delta=\Delta_1$. Use density in growing centered basis cubes in $\mathcal O\simeq\mathbb Z^n$; a fixed nonsingular integral affine substitution preserves convergence in density by injectivity. We use the trivial extension of functions at excluded points. Work after applying any character from the countable subgroup generated by all values and $c$ to $\mathbb T=\mathbb R/\mathbb Z$; we denote this projection by a bar. Such characters separate points by the divisibility argument of [the Gaussian proof, §1](PROOF.md).

With $B=\prod_{p\le 2^{r-1}}p$ and $Q=r!\,B$, we have
$$
 \Delta_{Qa}^r\overline F_j(z)\longrightarrow 0
     \quad\text{in density for every }a\in\mathcal O.                 \tag{4}
$$
Here are the details adapting [the Gaussian proof, §§2–3](PROOF.md).

* Fix a norm-length compatible integral basis for $\mathcal O$ as in [Kai, §§3,9](https://arxiv.org/pdf/2306.16983v5#page=11). Take a small closed basis box $\Omega$ with interior around $1$ in $K\otimes\mathbb R$ and $E_H=\mathcal O\cap H\Omega$ for dyadic $H$. We may ensure that all points of $\Omega$ are invertible in this real algebra, that their absolute norms range in $[a_0,b_0]$ with $0<a_0\le b_0<2^n a_0$, and that the ratios of any two points cannot be units of $\mathcal O$ other than 1. Indeed the ratio map is continuous there and $\mathcal O$ is a lattice. Thus each $E_H$ has at most one generator of any ideal, and the ranges of absolute norms of different blocks are disjoint.
* The prime transfer (2) there holds with $|\mathcal P_H|\asymp H^n/\log H$. Use [Kai, Corollary 9.2](https://arxiv.org/pdf/2306.16983v5#page=37) at $\mathfrak a=\mathcal O$ on this single convex cutoff inside a basis cube $[-N,N]^n$, $N\asymp H$. In the fixed-cutoff comparison $1-\theta_p\le n/p$ by the union bound over prime ideals, and cube pairs are still independent modulo $p$ by the same minor $\pm1$. The Bonferroni error for a selected product $b=N^{o(1)}$ is still $O_{K,r,\Omega}(b/N)$: the cube polytope now has dimension $n(r+1)$ and positive volume. The same finite-torus Cauchy–Schwarz bound uses $(\mathbb Z/P\mathbb Z)^n$ and normalizing factor $H^{-n}$. Prime powers of exponent at least 2 come from prime ideals of norm $O(H^{n/2})$, at most $O_K(H^{3n/4})$ such ideals by convergence of $\zeta_K(3/2)$, each giving $O_K(\log H)$ possible powers with at most one generator apiece in $E_H$. Their total weight is negligible. Prime elements have weight $n\log H+O(1)$.
* In the stationary argument use all ideal residues. Prime-element residues are independent, also across blocks by nonassociation. At a prime element $\pi$ the constrained value $\lambda_\pi$ is now $\overline c+\sum_j\overline F_j(\pi)$. Finitely many exceptions cost nothing in the limiting law, and the error bound remains $r/\mathrm N(\pi)^2$, with $\mathrm N$ the absolute norm. Mark translates $u$ in $[1,\eta H]^n$ for sufficiently small fixed $\eta>0$: distinct such translates have nonzero differences of norm $<a_0 H^n$ by homogeneity, so are distinct modulo $\pi$. Their number is $\asymp H^n$. Use a rounded block of side $M H$, with integer $M$ fixed large enough and the block centered up to rounding, containing all $u+j\pi$. The next block is a union of $2^n$ translates of the old shape. After division by $H^n$ entropy subadditivity gives $\sum_m I_m/H^n<\infty$ as before. True and independent mark probabilities are respectively $O_{K,r,\Omega}(H^{-n})$ and at least a fixed positive multiple of the unconditional failure probability. Since $|\mathcal P_H|/H^n\asymp 1/m$ for $H=2^m$, the same Pinsker argument and transfer give (6) of that proof.
* In the final cube averaging use $\mathcal O/W\mathcal O$ and its unit group. At rational $p\nmid B$ the residue fields have size at least $p>2^{r-1}$. No other step changes: the $c_i$ range over multiples of $B$ and the offsets $Qa/(j-i)$ are such multiples. This proves (4).

## 4. The complete part

For a fixed $F=F_j$ and any nonzero $x$, apply (4) with $a=x$ at $xz$ and $a=1$ at $z$. The $r$-th difference with step $Q$ of $\overline D(x,z)$ tends to zero in density. By (2) it is exactly zero wherever the arguments are nonzero, because any pattern of finite exact valuations occurring in these differences occurs on a full residue class. Since the characters separate points, the same vanishing holds in $A$.

For each prime ideal $\mathfrak p$, take $x$ with $v_{\mathfrak p}(x)=1$. The contribution
$$
 \Delta_Q^r \big[D_{\mathfrak p}(1,v_{\mathfrak p}(z))\big]
$$
is therefore constant over every pattern of finite valuations, by varying only the $\mathfrak p$-pattern via CRT. If $v=v_{\mathfrak p}(z)>\max_{1\le m\le r}v_{\mathfrak p}(Qm)$, the subsequent valuations equal $v_{\mathfrak p}(Qm)$ independently of $v$. It follows that $D_{\mathfrak p}(1,v)$ is eventually constant, say $\mu_{\mathfrak p}$. Moreover for $p>r+1$ not dividing $Q$, the local difference is zero by avoiding all $r+1$ roots, and for every $v\ge1$ the subsequent valuations are zero. Hence at these primes $D_{\mathfrak p}(1,v)=0$ for every $v$.

Thus (3) gives
$$
 F_j=U_j+V_j,\qquad
 V_j(z)=\sum_{\mathfrak p}(e_{\mathfrak p}(v_{\mathfrak p}(z))
                              -\mu_{\mathfrak p}v_{\mathfrak p}(z)),
$$
where $U_j$ is completely additive, $V_j$ is supported on finitely many prime ideals and each displayed local function stabilizes. In particular $V_j$ is periodic. Take a rational integer $D_0>0$ divisible by $Q$ and in all the period ideals. At $D_0 z$, the difference $\Delta_{D_0}^r\overline F_j$ tends to zero in density by (4); it equals $\Delta^r\overline U_j(z)$ off finitely many points. Consequently
$$
 \Delta^r\overline U_j(z)\longrightarrow0\qquad\text{in density}.      \tag{5}
$$
The sum $\sum_j\overline U_j(z+j)$ agrees off finitely many points with a periodic function, whose $r$-th difference is identically zero by (5) because each residue class has positive density. Hence the sum is polynomial modulo one of degree $<r$ on every line $z+\mathbb Z$ except finitely many lines. As usual this follows by lifting initial values and using Newton interpolation.

## 5. A mixed-row grid

Take any list $A_0,\ldots,A_{s-1}$ of completely additive circle functions satisfying (5), with $s\le r$, such that $U(z)=\sum_j A_j(z+j)$ is polynomial modulo one of degree $<h$ on every line parallel to $1$ (coset of $\mathbb Z$) except finitely many. We show that $G=\sum_j A_j$ vanishes identically.

First, $G$ is approximated in density by a function $P$ polynomial of degree $<h$ on each such line. Indeed take $L=r!$. As in (9) of [the Gaussian proof](PROOF.md),
$$
 G(z)+G(L)-
 \sum_{d=1}^{r}(-1)^{d+1}\binom rd\big[G(d)+U((L/d)z)\big]\longrightarrow0
$$
in density by (5) and complete additivity. The expression in square brackets has the required polynomial behavior outside finitely many lines, since multiplication by the integer $L/d$ is injective on $\mathcal O/\mathbb Z$ (use $\mathcal O\cap\mathbb Q=\mathbb Z$), and these exceptional lines have density zero as $n\ge2$. Define $P$ arbitrarily constant along any exceptional lines. Moreover for **each** fixed nonzero $w\in\mathcal O$, choose an integer $q>0$ with $b=q/w\in\mathcal O$. Then
$$
 P_w(z)=P(bz)-G(b)
$$
approximates $G$ in density and is polynomial of degree $<h$ on every $z+\mathbb Z w$.

Put $m=n(h-1)+1$. Fix $\alpha,\gamma\in\mathcal O$ with $\alpha+t\gamma\ne0$ for $0\le t\le m$. We claim
$$
 \Delta_\gamma^m G(\alpha)=0.                                        \tag{6}
$$
Let $M_t$ denote multiplication by $\alpha+t\gamma$, a rational linear map on $K$. There exists a rational basis $w_1,\ldots,w_n$ of $K$, with each $w_i\in\mathcal O$, such that every matrix obtained by selecting row $i$ from the matrix of $M_{t_i}$ in this same basis, independently for $0\le t_i\le m$, is nonsingular. Indeed these are finitely many rational nonvanishing conditions on the basis change, with denominators powers of its determinant. They hold simultaneously for a complex basis of $K\otimes_{\mathbb Q}\mathbb C$ diagonalizing multiplication via all embeddings, since all selected diagonal entries are nonzero. Thus after clearing denominators the product of the numerators and the basis determinant is a nonzero polynomial. It does not vanish at some rational matrix, since $\mathbb Q$ is infinite. A common scaling of the basis puts it inside $\mathcal O$.

Write $M_{\mathbf t}$ for the resulting mixed-row operator. Choose a positive integer $D$ so that for every $z\in\mathcal O$ the $w_i$-coordinates of all $D M_{\mathbf t}z$ are integral, by clearing denominators on an integral basis. On the grid $\{0,\ldots,m\}^n$ consider the array
$$
 G(D M_{\mathbf t}z).
$$
Each $h$-th difference along coordinate $i$ tends to zero in density in $z$: the fixed substitutions are nonsingular and integral, and after replacing $G$ by $P_{w_i}$ the difference is zero. Indeed as $t_i$ varies, the argument moves by a fixed integral multiple of $w_i$ at each step, since only one row varies and it varies affinely.

The diagonal difference of order $m$ then tends to zero in density. Expand
$$
 (E_1\cdots E_n-1)^m
 =\left(\sum_{i=1}^n(E_i-1)E_{i+1}\cdots E_n\right)^m
$$
in the coordinate shifts: each summand contains at least $h$ differences along some axis, and all evaluation indices stay within the grid. But the diagonal sequence is exactly
$$
 G(D)+G(z)+G(\alpha+t\gamma).
$$
Its $m$-th difference is independent of $z$, proving (6).

For any $\xi\in\mathcal O\setminus\mathbb Q$ it follows that $G(a+b\xi)$ on $a,b\ge0$, $(a,b)\ne(0,0)$ is a single bivariate polynomial modulo one. Indeed interpolate from $1\le a,b\le m$ by the two finite-difference recurrences (6) to the positive quadrant, then one step back to either axis away from the origin. Subtracting its values at $(0,t)$ and $(t,0)$ gives the constant $G(\xi)$ modulo one for all positive integers $t$. Extrapolation of this polynomial difference to $t=0$ forces $G(\xi)=0$. For every nonzero rational integer $a$ we also have $G(a)=G(a\xi)-G(\xi)=0$, as required.

## 6. Descent

Starting with $A_j=\overline U_j$, $s=h=r$ in §5, we have $\sum_j A_j=0$. If $s>1$, write
$$
 U(z)=\Delta\sum_{\ell=0}^{s-2}\left(\sum_{j>\ell}A_j\right)(z+\ell)
$$
off the exceptional lines (include the line through zero). The shorter list still satisfies (5); its shifted sum has degree $<h+1$ on each good line by summing the difference. Induction on $s$, using §5 at every stage, gives $A_j=0$ for every $j$. Since every character was allowed, all the $U_j$ vanish in $A$.

Finally apply the local CRT argument of §2 to the finitely supported functions $V_j$. For primes over $p>r$ the $r$ roots $-j$ are distinct modulo $\mathfrak p$ and do not exhaust the residue field. One may avoid all of them, or arrange that just one argument has any given positive valuation, so each corresponding local function vanishes. This proves (1) for $\beta=1$, and the reduction in §2 completes the theorem.
