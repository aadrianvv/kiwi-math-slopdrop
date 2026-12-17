# Expected face numbers of random polytopes in globally subanalytic bodies

**Theorem.** Let $K\subset\mathbb R^d$, $d\ge2$, be a full-dimensional compact convex body that is globally subanalytic (in particular, any semialgebraic convex body). Let $P_n$ be the hull of $n$ independent uniform points of $K$. Write $A_k(n)=\mathbb E f_k(P_n)$, $0\le k<d$, and $\Delta A(n)=A(n+1)-A(n)$. There are a rational $\alpha\in[0,1)$, a nonnegative integer $b$ and real polynomials $Q_k$ of degree $b$ with positive leading coefficients such that for every **fixed** integer $q\ge0$,
$$
 n^q\Delta^q A_k(n)=n^\alpha
 \left[
   \left(\prod_{j=0}^{q-1}(\alpha-j+\partial_L)\right)Q_k(L)
       \Big|_{L=\log n}
   +O(n^{-\eta})\right]
 \tag{1}
$$
for some $\eta>0$. The exponent $\alpha$ is zero precisely for polytopes, in which case $b=d-1$.

In particular for each fixed $q\ge1$ the sign of $\Delta^q A_k(n)$ is eventually $(-1)^{q-1}$. This includes eventual strict monotonicity of every expected face number. There is no uniform starting index over $q$ or $K$ asserted. Nor is this a statement for arbitrary nondefinable convex bodies. The proof uses the positive angle integrals of the arbitrary-boundary companion, including its comparison with the vertex count. It does **not** assume the cap volume or its inverse is subanalytic.

## 1. Keeping the cutting height

Use globally subanalytic throughout for the usual real structure with restricted analytic functions. Put $V=|K|$. For $u\in\mathbb S^{d-1}$ and $t$ strictly between the extremal heights along $u$, let
$$
 S(u,t)= K\cap\{x:\langle u,x\rangle=t\},\qquad
 w(u,t)=V^{-1}|K\cap\{x:\langle u,x\rangle\le t\}|.
$$
By the angle–section expansion (2)–(3) in [the arbitrary-boundary companion](random-polytope-fvector-arbitrary-boundary.md), $A_k(n)$ is a finite positive linear combination of integrals
$$
 n^{\underline p}\int_{\mathbb S^{d-1}}\int J_{p,k}(S(u,t))
                         (1-w(u,t))^{n-p}\,dt\,du ,
 \tag{2}
$$
where $p\in[k+1,d]$, $p\equiv d\bmod2$, and $n^{\underline p}$ is the falling factorial. Indeed $dw=|S|dt/V$ cancels the section-area denominator, and $w^{1-p}$ cancels the beta weight $w^{p-1}$. Here $J$ integrates the anchor simplex volume $\Delta_{p-1}$ times its total internal $k$-angle over $S^p$; the integrand is one for $p=1$.

Expand the angle and anchor integrations as in [the polytopal companion, §1](random-polytope-polytopal-increments.md). More explicitly, on each sphere chart omit a signed largest absolute coordinate, resolving ties deterministically. The Jacobian is the reciprocal of its absolute value, and projected coordinate vectors other than the omitted one give a semialgebraic orthonormal tangent frame by Gram–Schmidt. The anchors in this frame range over a bounded globally subanalytic set. For affinely independent anchors use Gram–Schmidt on their differences to identify the $(p-1)$-dimensional direction space with Euclidean space. For each labeled $k$-face integrate over the fraction of the unit ball lying in its tangent cone: membership in the positive hull of the vectors from the face barycenter to the anchors is semialgebraic. Multiply by $\Delta_{p-1}$, given by a Gram determinant, and ignore degenerate anchors. This writes (2) as a finite sum of
$$
 I(n)= n^{\underline p}\int_D g(z)\,(1-w(z))^{n-p}\,dz
 \tag{3}
$$
on bounded globally subanalytic domains $D$ with bounded positive globally subanalytic $g$ (discard its zero set). The extra variables in $z$ leave $w=w(u,t)$ unchanged.

By [Cluckers–Miller, Theorem 1.3](https://arxiv.org/pdf/0911.4373#page=3), $w$ is constructible: a finite sum of products of globally subanalytic functions and logarithms of positive such functions, since it is an integral of an indicator. More importantly, it is comparable to a **positive globally subanalytic** function $v$. Take $v$ to be the volume divided by $V$ of a largest-volume simplex inside the lower cap. Its value is definable by maximization over a nonempty compact fiber, positive at interior heights. For any point of that cap, all its barycentric coordinates with respect to a maximizing simplex have modulus at most one by replacing one vertex. In the affine frame of $d$ edge vectors at a vertex of the simplex the cap therefore lies in $[-1,1]^d$, proving
$$
                 v\le w\le 2^d d!\,v . \tag{4}
$$
This bounded-ratio property controls the logarithms even though the inverse cap-height operation need not preserve the globally subanalytic class.

## 2. A bounded constructible factor on monomial charts

Apply [Cluckers–Miller, JFA 2013, Theorem 1.5, pp. 1606–1607](https://rcluckers.perso.math.cnrs.fr/prints/CM_JFA.pdf#page=9) without parameters to $v,g$ and all the subanalytic factors and logarithm arguments in the expression for $w$. We give the details of the chart form used here.

This theorem partitions the domain into finitely many pieces, with the full-dimensional ones parametrized by analytic isomorphisms from $C\times(0,1)^r$, where $C$ is an open cell with compact closure away from zero in every coordinate. Either factor may have dimension zero. Lower-dimensional pieces contribute nothing. On each chart every nonzero listed function and the absolute Jacobian are, up to a nonzero constant, monomials in the coordinates with rational exponents times positive analytic units. The units are analytic up to the boundary: in the notation (1.6) of that paper the monomials entering the unit involve only the compactly based coordinates of $C$, and the other coordinates enter directly. Absorb the base monomials into the units, and substitute common powers on the open-cube coordinates to make all exponents integers, including in the new Jacobian. Write the parameters $(z',x)\in C\times(0,1)^r$. Then
$$
         g\,|\mathrm{Jac}|=x^B G(z',x),\qquad
         w=x^a R(z',x),
 \tag{5}
$$
where $x^s=\prod x_i^{s_i}$, $G$ is a positive analytic unit, and $a$ is the exponent vector of $v$, hence nonnegative by boundedness. Also $B_i>-1$ by integrability and the unit bounds. By (4), $R$ is bounded above and bounded away from zero.

We claim that $R$ extends continuously to the closed cube, with a uniform Hölder bound in each $x_i$, holding the other variables fixed. Indeed, expansion of the logarithms on the chart gives
$$
 R=x^{-M}\sum_\beta H_\beta(z',x)\prod_i(\log x_i)^{\beta_i},
 \tag{6}
$$
a finite sum with $M_i$ nonnegative integers and $H_\beta$ analytic on a neighborhood of the compact closure. For any $i$, expand in $x_i$ through degree $M_i$. Boundedness forces the coefficients at all powers below $M_i$ and also at power $M_i$ with a positive log power in $x_i$ to vanish identically, holding the remaining variables interior. These cancellations hold **separately** for each monomial in the remaining logarithms. Indeed distinct log monomials are independent over coefficients analytic up to the coordinate faces: in one variable the first nonzero Taylor order would give a nonzero polynomial in its logarithm plus a term tending to zero, impossible for an identity. Apply this one variable at a time to the remaining coordinates, keeping the base parameter fixed. Thus $H_\beta$ is divisible by $x_i^{M_i+\mathbf1_{\{\beta_i>0\}}}$ for every $i$ and hence by their product, by the Taylor series at coordinate corners. The quotients are analytic up to the closure on the chart. The functions $x_i(\log x_i)^j$, $j\ge1$, extend Hölder continuously, for instance with exponent $1/2$. This proves the claim. In particular all face restrictions of $R$ remain bounded away from zero.

If $a=0$ the chart contribution and each of its fixed differences are exponentially small. We next analyze any remaining chart, integrating the base parameter $z'$ implicitly with its ordinary Lebesgue measure.

## 3. Leading-order polynomial with a power-saving error

Fix a chart (5) with some positive $a_i$. Define
$$
 \lambda=\min_{i:a_i>0}\frac{B_i+1}{a_i}>0,\qquad
 I=\{i:a_i>0,\ (B_i+1)/a_i=\lambda\}.
$$
For a polynomial times an exponential $T(y)=P(y)e^{-y}$ consider
$$
 \mathcal L_T(n)=\int x^B G(z',x)T(n x^a R(z',x))\,dz'\,dx .
$$
We will show that for some polynomial $Q_T$ of degree at most $|I|-1$,
$$
 \mathcal L_T(n)=n^{-\lambda}\big[Q_T(\log n)+O(n^{-\eta})\big].
 \tag{7}
$$
For $T(y)=e^{-y}$ its degree is exactly $|I|-1$ with positive leading coefficient. Also
$$
 Q_{(c+y\partial_y)T}=(c-\lambda+\partial_L)Q_T
 \tag{8}
$$
for every constant $c$.

To prove this, set $F(t,x)=G(z',x)T(tR(z',x))$ with the base parameter suppressed. Let $P_i$ set $x_i=0$ in $F$, **keeping $t$ fixed**. Write
$$
 F=\sum_{J\subseteq I} F_J,\qquad
 F_J=\left(\prod_{i\in J}P_i\right)
     \left(\prod_{i\in I\setminus J}(1-P_i)\right)F .
$$
The term $F_J$ is independent of the $x_i$ with $i\in J$. With $\gamma=1/(2|I|)$ and some $c_0>0$ the Hölder estimates and positive lower bound for $R$ give
$$
 |F_J(t,x)|\le C e^{-c_0t}\prod_{i\in I\setminus J}x_i^\gamma .
 \tag{9}
$$
In fact, for each unprojected critical index $i$ take its single difference first and bound all others by sums of restrictions, giving a factor $x_i^{1/2}$; the minimum is bounded by the stated product. A polynomial in $t$ from derivatives is absorbed in the exponential. The same holds for $t\partial_t F_J$.

Choose $\eta>0$ small enough that
$$
 B_i-(\lambda+\eta)a_i+\gamma\mathbf1_{\{i\in I\}}>-1
 \qquad (1\le i\le r).
$$
For $J=\varnothing$, evaluating (9) at $t=n x^a$ and using $e^{-c_0t}\le C t^{-\lambda-\eta}$ gives a total $O(n^{-\lambda-\eta})$. For $J\ne\varnothing$, put $j=|J|$, $Y=\prod_{i\notin J}x_i^{a_i}$ and $D_J=((j-1)!\prod_{i\in J}a_i)^{-1}$. Integrate over the projected variables using $s_i=-a_i\log x_i$, then their sum and $t=nY e^{-\sum_{i\in J}s_i}$. Their contribution, including the remaining variables, is
$$
 \frac{D_J}{n^\lambda}\int
 \left(\prod_{i\notin J}x_i^{B_i-\lambda a_i}\right)
 \int_0^{nY} t^{\lambda-1}
         (\log(nY/t))^{j-1} F_J(t,x)\,dt\,dx_{\bar J}\,dz'.
 \tag{10}
$$
Extend the inner upper limit to infinity. On $t\ge nY$ the absolute log power is at most $C(t/(nY))^\eta$, so (9) and the choice of $\eta$ make the resulting error $O(n^{-\lambda-\eta})$. The resulting integral is a polynomial in $\log n$ times $n^{-\lambda}$, with absolutely converging coefficients, since powers of the remaining logarithms are integrable with the available exponent slack. This proves (7). Only $J=I$ contributes at degree $|I|-1$, and its integral with $T(y)=e^{-y}$ is strictly positive by the unit bounds.

Replacing $T$ by $(c+y\partial_y)T$ applies $c+t\partial_t$ to $F_J$. Integrating by parts in $t$ in the extended integral (10) gives (8): the power contributes $-\lambda$, the log polynomial contributes its $L$ derivative, and both endpoint terms vanish by $\lambda>0$ and exponential decay. This argument acts on the exact coefficient integrals, not on a differentiated big-O remainder.

## 4. Every fixed finite difference

In (3) the discrete Leibniz rule gives
$$
 \Delta^q\!\left(n^{\underline p}(1-w)^{n-p}\right)
 =(1-w)^{n-p}\sum_{h=0}^{\min(p,q)}
 \binom qh p^{\underline h}n^{\underline{p-h}}
                         (1-w)^h(-w)^{q-h}.
$$
Consequently with $y=nw$ and
$$
 T_q(y)=e^{-y}\sum_{h=0}^{\min(p,q)}
              \binom qh p^{\underline h}(-y)^{q-h}
       =\left(\prod_{j=0}^{q-1}(p-j+y\partial_y)\right)e^{-y},
$$
we have uniformly on $0<w<1$
$$
 n^{q-p}\Delta^q\!\left(n^{\underline p}(1-w)^{n-p}\right)
       =T_q(y)+O_{p,q}(n^{-1}e^{-y/4}).
 \tag{11}
$$
For the second identity for $T_q$, differentiate $v^p e^{-vy}$ $q$ times at $v=1$. For (11) use $n^{\underline{p-h}}/n^{p-h}=1+O_p(n^{-1})$. At $y\le n/2$, the exponents $(n-p+h)\log(1-y/n)$ and $-y$ differ by $O_p((y+y^2)/n)$ and are at most $-y/2$ for large $n$. At $y>n/2$ both exponentials are already at most $e^{-y/2}$. Polynomial factors are absorbed by the relaxed exponential.

The error term in (11) integrates to $O(n^{-1-\lambda}(1+\log n)^{|I|-1})$ by (7) for $e^{-y}$ at $n/4$. Thus, decreasing $\eta$ if needed, this chart has the asserted expansion (1) with exponent $p-\lambda$ and polynomial $Q_{\exp(-y)}$, by iterating (8). Summing over the finitely many charts and terms of (2) gives the same expansion with $\alpha$ the **largest** $p-\lambda$: all smaller powers are absorbed into a reduced $\eta$, and leading coefficients of the polynomials at common power and maximal degree cannot cancel. There is at least one such chart since the expected face counts do not tend to zero.

## 5. Identifying growth and signs

For almost surely simplicial hulls we have $f_k(P_n)\ge f_0(P_n)/(k+1)$ by vertex incidences. Conversely
$$
 A_k(n)\le C_d A_0(n)
$$
by the John-ellipsoid angle comparison (4) of the arbitrary-boundary companion, since every positive $p$ term in (2) also occurs in the vertex formula. Thus all $k$ have a common power and common log degree. Moreover $A_0(n)=o(n)$: the chance that the last point is outside the previous hull equals $A_0(n)/n$, and the increasing hulls converge almost surely to $K$ by density, so the expected omitted volume tends to zero. This proves $\alpha<1$.

For a polytope, [Reitzner, Adv. Math. 191 (2005), Theorem 8](https://doi.org/10.1016/j.aim.2004.03.006) gives the known positive leading multiple of $(\log n)^{d-1}$, so $\alpha=0$, $b=d-1$. Otherwise $K$ has infinitely many exposed points: if only finitely many existed, their convex hull would have the same support function as $K$ at every differentiability direction, hence everywhere. The exposed set is globally subanalytic by its defining quantifiers, so some coordinate projection contains an interval. By definable choice and piecewise continuity, on a nondegenerate compact subinterval we may choose continuous globally subanalytic functions $x(s)\in K$ with this coordinate equal to $s$ and unit normals $u(s)$ exposing $x(s)$ uniquely.

For all sufficiently small $r>0$ the function
$$
 b(r)=\min_{\substack{s\text{ in that subinterval},\ y\in K\\
                        |y-x(s)|\ge r}}
             \langle u(s),x(s)-y\rangle
$$
is positive by compactness, and globally subanalytic. Hence $b(r)\ge c r^M$ for some $c,M>0$, by one-variable subanalytic growth. The cap with strict support deficit below $b(r)$ is contained in the radius-$r$ ball about $x(s)$ and contains the homothet of $K$ about $x(s)$ with ratio $b(r)/(2\operatorname{diam}K)$. At $r=n^{-1/(Md)}$, each has probability mass at least $c'/n$. Choosing a $3r$-spaced grid in the subinterval gives $\gg1/r$ disjoint caps. Each hit cap contains a hull vertex, since a maximizer among sample points in that normal direction lies in the cap. The hit probabilities are bounded below independently of $n$, hence $A_0(n)\gg n^{1/(Md)}$. Therefore $\alpha>0$ in this case.

Finally, if $0<\alpha<1$, the leading coefficient after applying the operator in (1) is multiplied by $\alpha(\alpha-1)\cdots(\alpha-q+1)$, with the claimed sign. If $\alpha=0$ and $q\ge1$, the top degree drops from $b=d-1\ge1$ to $b-1$ and the leading coefficient is multiplied by $(-1)^{q-1}(q-1)!\,b$. The power-saving errors give eventual strictness also in this latter case. $\square$

## Context

The [Devillers–Glisse–Goaoc–Moroz–Reitzner paper on monotonicity](https://arxiv.org/abs/1211.7020) treats, in particular, eventual facet monotonicity under positive pure-power growth. [Aiger](https://arxiv.org/abs/2612.05819) addresses every sample size and arbitrary convex bodies in dimension three. The arbitrary-boundary angle companion gives first-order adjacent asymptotics at the affine-surface-area scale, with no eventual sign concluded there at zero affine surface area; the polytopal companion isolates logarithmic first differences and a separate criterion requiring globally subanalytic cap mass. The present proof uses both methodological inputs, but keeps the original cutting height to handle all globally subanalytic bodies, including those whose cap masses involve logarithms. The external analytic inputs are Cluckers–Miller's integration and rectilinearization theorems, not a new rectilinearization theorem. Targeted searches for subanalytic or semialgebraic face-number asymptotics and monotonicity did not identify this precise result; priority remains provisional.
