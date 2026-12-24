# Rational irrationality exponents for first-order inhomogeneous Mahler equations

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r091.md)

**Theorem.** Suppose $`d\ge2`$ is an integer and $`f\in\mathbb Q((z^{-1}))`$ satisfies

```math
 B(z) f(z)=A(z) f(z^d)+C(z),\qquad A,B,C\in\mathbb Q[z],\quad AB\ne0.
```

Let $`b`$ be an integer with $`|b|\ge2`$ strictly inside the domain of convergence of the Laurent expansion at infinity. If $`f(b)`$ is irrational, its irrationality exponent is rational. For a fixed $`f`$, the exponent is the same at every such irrational value.

## Prior work and what is new

[Badziahin, Theorems 1 and 2](https://arxiv.org/pdf/1806.02946#page=2) treated the homogeneous case $`C=0`$. [Rajchert, Theorem 3.13](https://arxiv.org/pdf/2411.10733#page=24) extended the continued-fraction formula to the inhomogeneous case under a nonvanishing condition along the orbit. In particular the formula already gives base independence on that domain. [Chapter 4](https://arxiv.org/pdf/2411.10733#page=27) gives the large-gap machinery, including a bound on primitive gaps. [Theorem 6.9](https://arxiv.org/pdf/2411.10733#page=60) proves rationality under extra conditions on non-cyclotomic and cyclotomic factors, and [the conclusion](https://arxiv.org/pdf/2411.10733#page=62) proposes removing or weakening them.

The main addition is §2: the polynomial cancellations are eventually periodic without those conditions. This gives unconditional rationality for **irrational values in the stated first-order class**. Section 4 also covers bases where an initial iterate meets a zero of $`AB`$. The [effective supplement](../../../bijections-and-methods/r173-computing-mahler-exponents/PROOF.md) concerns computation and is not used here. Higher-order Mahler equations and the [general automatic-number question of Adamczewski and Rivoal, footnote 2](https://rivoal.perso.math.cnrs.fr/articles/imarn.pdf#page=2) remain outside this argument.

Write $`a=A/B`$, $`c=C/B`$, $`T R=a(z)R(z^d)+c(z)`$, $`r=\deg A`$, $`s=\deg B`$, and $`H=r+s`$. We may clear scalar denominators so all three polynomials have integer coefficients. Assume $`f`$ is nonrational, since a rational function regular at $`b`$ takes a rational value there. In particular $`H>0`$: if both $`A,B`$ were constant, comparison of negative Laurent coefficients would force them all to vanish, first at indices not divisible by $`d`$, then by induction on their $`d`$-divisibility. For a Laurent series $`g`$, $`\deg g`$ is its largest exponent of $`z`$, with $`\deg0=-\infty`$.

## 1. Convergents and large gaps

Let $`P_j/Q_j`$ be the convergents of the Laurent continued fraction of $`f`$, starting at its polynomial part. Write $`u_j=\deg Q_j`$, so $`0=u_0<u_1<\dots`$. We recall that

```math
 \deg(f-P_j/Q_j)=-u_j-u_{j+1}.
```

Indeed, the continued fraction algorithm takes polynomial parts and inverts the remainders. Each partial quotient after the first has positive degree. The usual two-term continuant recursions give consecutive determinant $`\pm1`$ and denominator degrees increasing by the degree of the new partial quotient. Substituting the complete quotient $`x`$ after index $`j`$ gives $`f=(P_j x+P_{j-1})/(Q_j x+Q_{j-1})`$, with $`\deg(Q_j x+Q_{j-1})=u_{j+1}`$, proving the formula. Conversely, if reduced $`P/Q`$ has $`u=\deg Q`$ and $`\deg(f-P/Q)<-2u`$, it is a convergent. Choose $`u_j\le u<u_{j+1}`$. The difference from $`P_j/Q_j`$ has degree strictly below $`-u-u_j`$, forcing equality by cross multiplication.

Call $`[u,v]=[u_j,u_{j+1}]`$ the gap of $`R=P_j/Q_j`$, with length $`\ell=v-u`$. Call it large when $`\ell>H/(d-1)`$. Applying $`T`$ gives an unreduced pair

```math
 (A(z)P_j(z^d)+C(z)Q_j(z^d),\ B(z)Q_j(z^d)).
```

Its monic gcd $`G`$ divides $`AB`$ since the input pair remains coprime under substitution and the matrix of the transformation has determinant $`AB`$. Put $`g=\deg G`$. The new denominator degree and the negative degree of the new error after multiplying by the reduced denominator are

```math
 u'=du+s-g,\qquad v'=dv-r+g. \qquad\text{(1)}
```

In particular $`\ell'=d\ell-H+2g>\ell`$ for a large gap. Thus $`TR`$ is again a convergent, and the length grows strictly at each iteration.

Every large gap is on a forward chain from a large gap of length at most

```math
 M=H+dH/(d-1).
```

Here is a short descent. If $`\ell>M`$, then

```math
 S(z)=\frac{B(z)R(z)-C(z)}{A(z)}
```

has reduced denominator degree $`w\le u+r`$ and satisfies

```math
 -\deg(S-f(z^d))=u+v+r-s\ge 2w+\ell-H.
```

For each $`d`$th root of unity $`\zeta`$, the difference $`S(z)-S(\zeta z)`$ therefore has degree below $`-2w`$, so vanishes. Hence $`S=R_*(z^d)`$ for $`R_*\in\mathbb Q(z)`$, as follows also by expanding in the basis $`1,z,\dots,z^{d-1}`$ over $`\mathbb Q(z^d)`$. The reduced denominator degree of $`R_*`$ is $`w/d`$, and its approximation to $`f`$ has negative error degree exceeding twice this by at least $`(\ell-H)/d>H/(d-1)`$. Thus $`R_*`$ is a large-gap convergent and $`TR_*=R`$. Descent terminates since the positive integer lengths decrease.

## 2. Local cancellation along a chain

Fix any large-gap convergent $`R_0`$. Set $`R_n=T^n R_0`$ in reduced form and let $`G_n`$ be the gcd at the step from $`R_n`$ to $`R_{n+1}`$. We prove that **$`G_n`$ is eventually periodic**. All $`R_n`$ are distinct since their gap lengths strictly increase.

For any finite algebraic point $`x`$, let $`h_n(x)`$ be the order of the pole of $`R_n`$ there, zero if regular. Let $`e_x=1`$ for $`x\ne0`$ and $`e_0=d`$. Counting the orders in the unreduced and reduced denominators gives

```math
 \mathrm{ord}_x G_n
 =\mathrm{ord}_x B+e_x h_n(x^d)-h_{n+1}(x). \qquad\text{(2)}
```

This integer is between zero and $`\mathrm{ord}_x(AB)`$. We analyze pole orders by using

```math
 \Delta_n=R_{n+1}-R_n
 =\left(\prod_{i=0}^{n-1}a(z^{d^i})\right)\Delta_0(z^{d^n}). \qquad\text{(3)}
```

### 2.1. Infinite forward orbit

Let $`x\ne0`$ be algebraic and not a root of unity. The points $`x_n=x^{d^n}`$ are distinct. By (3), $`\mathrm{ord}_x\Delta_n`$ is eventually a constant $`m`$, since only finitely many $`x_n`$ hit a zero or pole of $`a`$ or $`\Delta_0`$. Let $`t_n`$ denote the coefficient of $`(z-x)^m`$ in $`\Delta_n`$. For all sufficiently large $`n`$,

```math
 \frac{t_{n+1}}{t_n}
 = a(x_n)\frac{\Delta_0(x_n^d)}{\Delta_0(x_n)}.
```

The rational function on the right, with variable $`x_n`$, has strictly negative degree. Indeed $`\deg(f-R_0)=-u-v`$ for a large gap, while $`\deg(f-R_1)=r-s-d(u+v)<-u-v`$. Consequently $`\deg\Delta_0=-u-v`$ and the degree in question is $`r-s-(d-1)(u+v)<0`$.

There is an absolute value on $`\mathbb Q(x)`$ with $`|x|>1`$ (possibly non-Archimedean). Otherwise $`x`$ is an algebraic integer with all conjugates of modulus at most one, so its powers have monic minimal polynomials of bounded degree with bounded integer coefficients, contradicting distinctness. Here one can see the integrality assertion by taking all conjugates in each algebraic closure of $`\mathbb Q_p`$ and using the elementary symmetric functions to see that the monic minimal polynomial is integral at every prime.

For this absolute value, $`|t_{n+1}/t_n|\to0`$. Thus the coefficient of $`(z-x)^m`$ in $`R_n`$ can vanish at most once sufficiently far out. Indeed a second zero would give a vanishing sum of consecutive $`t_i`$, impossible once each term has modulus below one third of the preceding one. All coefficients below $`m`$ have already stabilized by (3). It follows that $`h_n(x)`$ is eventually constant.

### 2.2. The ramified point zero

Put $`m_n=\mathrm{ord}_0\Delta_n`$. Then $`m_{n+1}=d m_n+\mathrm{ord}_0 a`$. If $`m_n\to+\infty`$, the principal parts of $`R_n`$ stabilize. If $`m_n\to-\infty`$, the orders strictly decrease, so eventually $`h_{n+1}(0)=-m_n`$. In this case (2) is eventually constant by the same recurrence.

Otherwise $`m_n=m`$ is constant. The leading coefficients of $`\Delta_n`$ form a geometric progression of nonzero ratio $`\lambda`$, the leading Laurent coefficient of $`a`$ at zero. If $`\lambda`$ is not a nontrivial root of unity, no nonempty consecutive sum vanishes. Thus the coefficient in $`R_n`$ at order $`m`$ is eventually nonzero and the lower coefficients are fixed. If $`\lambda`$ has order $`L>1`$, consider $`R_{n+L}-R_n`$. Its order is strictly above $`m`$ by cancellation, and finite by distinctness. These new orders satisfy the same one-step recurrence, hence tend to $`+\infty`$. The principal parts now stabilize on each residue class modulo $`L`$. In each case (2) is eventually periodic.

### 2.3. Roots of unity, including preperiodic points

Fix a root of unity $`x`$. Choose $`j\ge0`$ and $`p\ge1`$ such that $`y=x^{d^j}`$ satisfies $`y^D=y`$ for $`D=d^p`$. For each $`0\le t<p`$, write

```math
 U_k=R_{j+t+kp},\qquad V_k=R_{t+kp},\qquad
 U_k=b_j(z)V_k(z^{d^j})+c_j(z),
```

where $`T^i R=b_i(z)R(z^{d^i})+c_i(z)`$ and $`b_i\ne0`$. Let $`E_k=V_{k+1}-V_k`$. Then

```math
 E_{k+1}=b_p(z)E_k(z^D),\qquad
 \mathrm{ord}_y E_k=m+k\rho,\quad
 \rho=\mathrm{ord}_y b_p.
```

Indeed $`z\mapsto z^D`$ fixes $`y`$ with derivative $`D`$. Thus $`U_{k+1}-U_k`$ has order $`\mathrm{ord}_x b_j+m+k\rho`$ at $`x`$. For $`\rho>0`$ the principal parts stabilize. For $`\rho<0`$ the strictly decreasing orders eventually give the pole order of $`U_{k+1}`$ by negation. In either case the pole order is eventually affine in $`k`$.

Suppose $`\rho=0`$. The leading coefficient of $`E_k`$ at $`y`$ progresses geometrically with ratio $`\lambda=b_p(y)D^m`$. The leading coefficients of $`U_{k+1}-U_k`$ at $`x`$ have the same ratio, since the pullback and multiplication contribute a fixed nonzero scalar. As at zero, if $`\lambda`$ is not a nontrivial root of unity, the pole order of $`U_k`$ eventually stabilizes.

If $`\lambda`$ has order $`L>1`$, use $`F_k=V_{k+L}-V_k`$. By cancellation $`m'=\mathrm{ord}_y F_0>m`$, and $`F_0\ne0`$. Since $`F_{k+1}=b_p(z)F_k(z^D)`$, the order stays $`m'`$ and the leading coefficient ratio becomes $`\lambda D^{m'-m}`$. Along any residue class modulo $`L`$, the leading coefficients of $`U_{k+L}-U_k`$ therefore have ratio $`D^{L(m'-m)}>1`$. No nonempty consecutive sum along that class vanishes. Again the pole order eventually stabilizes on the class.

We have shown that for every root of unity $`x`$, the sequence $`h_n(x)`$ is eventually affine on each residue class for some modulus. Taking a common modulus for $`x`$ and $`x^d`$, (2) is eventually affine on each class and bounded, hence constant there. Together with the other cases, and since $`G_n`$ is monic and divides the fixed polynomial $`AB`$, this proves the claimed eventual periodicity.

## 3. Rationality of the limiting degree ratio

Write $`L=\limsup_{j\to\infty}u_{j+1}/u_j`$. Along a forward chain of large gaps $`[U_n,V_n]`$, (1) shows that $`U_n/d^n`$ and $`V_n/d^n`$ converge to rationals. For example, the former limit is

```math
 U_0+\sum_{n\ge0}(s-\deg G_n)d^{-n-1},
```

rational by Section 2. It is positive since $`U_n`$ is unbounded (the gaps are all distinct), so one may start the tail at an index $`k`$ with $`U_k>H/(d-1)`$ and use $`U_{n+1}\ge dU_n-H`$. Each chain thus has a finite rational limiting ratio.

If $`L>1`$, choose gaps whose left endpoints tend to infinity and whose ratios approach $`L`$, allowing initially $`L=+\infty`$. Eventually they are large. By Section 1 they descend from gaps of length at most $`M`$. A chain starting at left endpoint $`U_0>H/(d-1)`$ with such a length satisfies

```math
 \frac{V_n-U_n}{U_n}
 \le \frac{M+H/(d-1)}{U_0-H/(d-1)},
```

by $`|\ell'-d\ell|\le H`$ and (1). Thus only bounded starting endpoints can occur in the chosen tail. Passing to a single chain proves that $`L`$ is its finite rational limiting ratio. This also covers all possibilities together with $`L=1`$.

## 4. Specialization to integers

We give a direct version of the continued-fraction argument of Badziahin and Rajchert. First assume $`A(b^{d^i})B(b^{d^i})\ne0`$ for every $`i\ge0`$. Use $`\log`$ to base $`|b|`$. For each fixed convergent $`P_j/Q_j`$, clear scalar denominators, iterate the polynomial pair from Section 1 **without reduction** $`k`$ times, and evaluate at $`b`$, obtaining integers $`P_{j,k},Q_{j,k}`$. With $`\xi=f(b)`$ one has

```math
\begin{aligned}
 Q_{j,k} &= Q_j(b^{d^k})\prod_{i<k} B(b^{d^i}),\\
 Q_{j,k}\xi-P_{j,k} &=(Q_j f-P_j)(b^{d^k})\prod_{i<k} A(b^{d^i}).
\end{aligned}
```

Neither quantity vanishes for large $`k`$, by their nonzero leading Laurent terms and the orbit condition. Their logarithms satisfy

```math
\begin{aligned}
 \log |Q_{j,k}| &= (u_j+s/(d-1))d^k+O_j(k+1),\\
 -\log |Q_{j,k}\xi-P_{j,k}| &= (u_{j+1}-r/(d-1))d^k+O_j(k+1).
\end{aligned} \qquad\text{(4)}
```

For each polynomial factor the logarithm differs from its degree times $`d^i`$ by a bounded amount. This explains the error terms even for nonmonic polynomials.

Taking $`j`$ sufficiently large, the second line gives nonzero integer linear forms tending to zero, which already proves $`\xi`$ irrational. Dividing by $`Q_{j,k}`$ gives

```math
 \mu(\xi)\ge 1+\frac{u_{j+1}-r/(d-1)}{u_j+s/(d-1)}.
```

Here $`\mu`$ is the supremum of exponents for which $`|\xi-p/q|<q^{-\mu}`$ holds infinitely often. Reducing the fractions can only improve the bound, and they approach $`\xi`$ without equaling it. Taking the limsup gives $`\mu(\xi)\ge1+L`$.

For the converse, fix $`\epsilon>0`$. Choose $`J`$ sufficiently large that for all $`j\ge J`$,

```math
 u_{j+1}\le (L+\epsilon)u_j,\qquad
 \frac{r}{(d-1)u_J}<\frac{\epsilon}{2(1+\epsilon)},\quad
 \frac{s}{(d-1)u_J}<\epsilon.
```

For a positive integer $`q`$ tending to infinity put $`X=\log q`$. Choose $`k`$ so that

```math
 u_J\le Y=(1+\epsilon)X/d^k<du_J,
```

and choose $`j`$ by $`u_j\le Y<u_{j+1}`$. These $`j`$ range over a fixed finite set and $`k\to\infty`$. For both $`i=j,j+1`$, (4) gives

```math
 |Q_{i,k}\xi-P_{i,k}|<1/(2q),\qquad
 \log|Q_{i,k}|\le (L+2\epsilon)(1+\epsilon)X+o(X).
```

Indeed $`(u_{i+1}-r/(d-1))d^k>(1+\epsilon/2)X`$, and $`u_i\le(L+\epsilon)Y`$. The two approximants are distinct because their determinant is the nonzero consecutive determinant evaluated at $`b^{d^k}`$ times $`\prod_{t<k}(AB)(b^{d^t})`$. For every integer $`p`$, at least one therefore satisfies $`|pQ_{i,k}-qP_{i,k}|\ge1`$. Consequently

```math
 |\xi-p/q|\ge\frac{1}{2q|Q_{i,k}|}.
```

Letting $`\epsilon`$ decrease to zero proves $`\mu(\xi)=1+L`$.

Finally take any $`b`$ as in the theorem. Choose $`N`$ large enough that $`b^{d^N}`$ satisfies the orbit condition. The preceding argument shows $`f(b^{d^N})`$ is irrational with exponent $`1+L`$. Since the orbit of $`b`$ stays in the convergence domain, the functional equation and its iterates hold there by the Laurent identity. The meromorphic identity

```math
 f(z)=b_N(z) f(z^{d^N})+c_N(z)
```

uses the rational functions of Section 2.3. Neither coefficient can have a pole at $`b`$. Indeed the coefficient of the highest pole on the right would give a nontrivial rational linear relation between $`1`$ and $`f(b^{d^N})`$, since the left side is regular. Now $`b_N(b)=0`$ yields a rational value. Otherwise $`f(b)`$ is an invertible rational affine transform of $`f(b^{d^N})`$, which preserves the exponent by transforming approximants in both directions with at most a constant factor in the denominator. This proves the theorem.

## 5. A family with a denominator root inside the unit circle

For $`d\ge5`$ let

```math
 f(z)=\sum_{k\ge0}\frac{z^{d^k}}{\prod_{i=0}^k(2z^{d^i}-1)^3}.
```

For every integer $`b`$ with $`|b|\ge2`$,

```math
 \mu(f(b))=1+\frac{2(d-1)}3.
```

This gives, for example, $`11/3`$ at $`d=5`$. The series converges locally uniformly for $`|z|>1`$ by $`|2w-1|>|w|`$ there. Its equation is $`(2z-1)^3 f(z)=f(z^d)+z`$, so the root $`1/2`$ fails the expanding complex root condition of [Rajchert's Lemma 6.3(b)](https://arxiv.org/pdf/2411.10733#page=48). There is also no rational particular solution, as would be needed to remove the inhomogeneous term by an invertible rational affine change. Indeed any nonzero finite pole of such a solution would propagate to all its iterated preimages, and a pole at zero would have its order multiplied by $`d`$ on the right. For a polynomial of degree $`n\ge1`$ one would need $`3+n=dn`$, impossible, and a constant fails as well. In particular $`f`$ is nonrational, so Section 4 proves the asserted irrationality.

The leading degree is $`-2`$, giving a large gap $`[0,2]`$ for $`R_0=0`$. Along this chain there is never a cancellation. For $`w=2^{-d^j}`$ with $`j\ge1`$ one has $`|R_n(w)|_2<1`$ for every $`n`$. This follows by induction from $`R_{n+1}(w)=(R_n(w^d)+w)/(2w-1)^3`$, since $`|2w-1|_2=2^{d^j-1}`$ and $`|w|_2=2^{d^j}`$. All these evaluations are regular by the same recursion. Hence $`R_n(2^{-d})+1/2\ne0`$, so no factor $`2z-1`$ cancels. Formula (1) gives

```math
 U_n=3(d^n-1)/(d-1),\qquad V_n=2d^n.
```

The limiting ratio is $`2(d-1)/3`$.

To check all competing chains put $`K=3/(d-1)\le3/4`$. The consecutive gaps up to endpoint $`2d`$ are $`[0,2],[2,3],[3,2d]`$, since the first and third belong to the displayed chain and there is no integer between 2 and 3. By Section 3, for a chain starting at $`[2,3]`$ the excess of the limiting ratio over one is at most $`(1+K)/(2-K)\le7/5`$, using its actual length in place of $`M`$. For every starting gap of length at most $`M=6+K`$ with left endpoint at least $`2d`$, the excess is at most $`(6+2K)/(2d-K)\le30/37`$. Both bounds are below $`2(d-1)/3-1\ge5/3`$. Thus the displayed chain supplies the limsup.
