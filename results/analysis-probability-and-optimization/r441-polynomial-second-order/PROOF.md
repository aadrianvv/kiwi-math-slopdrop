# One finitely branched solution of a second-order polynomial equation

> **Verification campaign (2026-12):** VERIFIED-AFTER-REPAIR (internal review) — [report](../../../review/reports/r441.md). This is not peer review or formal verification.

We distinguish the case of a solution of **genuine order two**, meaning that it satisfies no first-order algebraic differential equation over the indicated coefficient field. There is no bound in advance on the number of sheets.

## 1. Statement

Let $\mathcal M$ be the meromorphic functions on the complex plane, $\mathcal L$ an algebraic closure, and $D=d/dz$. Thus the elements of $\mathcal L$ are the algebroid functions. For the coefficient field $K$ take either of the two fields in the [exceptional-radii appendix](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/malmquist-finite-branching/EXCEPTIONAL.md):

* the algebroids of Nevanlinna characteristic $O_\circ(\varphi)$, where $\log r=O(\varphi)$;
* the algebroids of characteristic $o_\circ(\varphi)$, where $\log r=o(\varphi)$.

The subscript permits an exceptional set of radii of finite linear measure, possibly depending on the function. The first choice with $\varphi(r)=\log r$ gives the algebraic functions over $\mathbb C(z)$; the second may use the characteristic of a transcendental algebroid solution itself. Both fields are algebraically closed differential fields with constants $\mathbb C$.

**Theorem.** Let $P\in K[X]$ have degree $n\ge2$ and suppose
$$
 D^2y=P(y),\qquad y\in\mathcal L\setminus K .
 \tag{1}
$$
If $y,Dy$ are algebraically independent over $K$, then **$n=2,3$ or $5$**. In a normalized coordinate the three cases have the following exact necessary forms.

Write $P(X)=\sum_{j=0}^n p_j X^j$. Choose $A\in K^\times$ so $A^{n+3}p_n=L$, with $L=6,2,3/4$ in degrees $2,3,5$ respectively. Put
$$
 B=\begin{cases}
 \big((D^2A)/A-p_1\big)/(2p_2),& n=2,\\
 -p_{n-1}/(np_n),& n\ge3.
 \end{cases}
$$
The extra term in degree two is needed because the change of local time and dependent variable contributes a linear term. Set
$$
 Y=(y-B)/A,\qquad \partial=A^2D.
$$
There is a $Z\in K$ with $\partial Z=1$. For constants $\ell,\gamma\in\mathbb C$ with $\ell\ne0$, the equations after choosing the additive constant of $Z$ are
$$
\begin{array}{ll}
 n=2: & \partial^2Y=6Y^2+\ell Z,\\
 n=3: & \partial^2Y=2Y^3+\ell ZY+\gamma,\\
 n=5: & \partial^2Y=\tfrac34Y^5+\ell ZY^3+
                  \big((\ell Z)^2/4+\gamma\big)Y .
\end{array}
\tag{2}
$$
Thus up to constant rescaling these are Painlevé I, Painlevé II, and the square-root lift of Painlevé IV with its inverse-linear coefficient zero. If the original leading coefficient is constant and the coefficients are meromorphic, the solution in the first two cases is meromorphic and in the last case has exactly two sheets.

If $y,Dy$ are algebraically dependent, (1) instead admits the [first-order reduction](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/malmquist-finite-branching/EXCEPTIONAL.md): $K(y,Dy)$ contains a Fuchsian differential subfield of index at most $[\mathcal M(y):\mathcal M]$, hence a Riccati or elliptic reduction as described in [the first-order proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/malmquist-finite-branching/PROOF.md), §§5–7. **No restriction to the three degrees is asserted in this alternative.** For example $y'=y^m+y$ for integer $m\ge3$ has algebroid solutions $y=(C e^{-(m-1)z}-1)^{-1/(m-1)}$, $C\ne0$, and gives an autonomous equation (1) of degree $2m-1$.

**Comparison.** [Kecker's thesis, pp. 11 and 61–64](https://discovery.ucl.ac.uk/id/eprint/1458551/2/PhDthesisTK_final.pdf#page=61) formulates the broader single-solution reduction programme, derives the dominant-pole growth estimate for the polynomial class, and treats the quadratic-over-meromorphic quintic. [Halburd–Kecker (2014), Theorem 1.2 and §3](https://pure.port.ac.uk/ws/files/2953593/IL70_Article_Halburd_Kecker.pdf#page=4) give the latter result with a Riccati alternative. [Steinmetz (2021), Theorems 3 and 5 and their proofs in §§5 and 7](https://doi.org/10.1007/s40315-020-00356-3) already obtain the normalized degree-two and degree-three one-algebroid reductions with algebraic coefficients, and discuss admissible extensions; the cubic proof uses the same sign-cancelling expression. [Halburd (2025), Theorem 4.4, (36)–(37), and Theorems 4.5–4.6](https://arxiv.org/pdf/2502.15103v1#page=23) obtains the degree restriction $2,3,5$ for the all-solutions algebro-Painlevé property in a more general class, uses the normalization above, and allows additional lower terms in the necessary quintic forms. The new point here is to force an algebraic correspondence for the generic movable-pole monodromy from **one** globally algebroid solution of unrestricted finite sheet number. In particular this restricts the degree among all polynomial equations and forces the quintic form without a two-sheet assumption, after separating off all first-order algebraic reductions over $K$. No classification of the broader all-solutions property is claimed.

## 2. Growth bookkeeping

Write $T=T(r,y)$. Say a nonnegative quantity is *small* if it satisfies the defining bound for $K$, and *negligible* if for every $\epsilon>0$ it is bounded by
$$
 \epsilon T + \text{a small quantity depending on }\epsilon
 \tag{3}
$$
outside a set of finite linear measure also allowed to depend on $\epsilon$. Thus $T$ is not negligible (use $\epsilon=1/2$). Finite sums and fixed constant multiples preserve negligibility. This convention lets us use arbitrarily high, but always fixed, auxiliary degrees without needing common exceptional sets.

Use the normalized characteristic, counting with local multiplicities on a finite cover and dividing by its degree, as in [§1 of the first-order proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/malmquist-finite-branching/PROOF.md). For nonconstant $h\in\mathcal L$, (A)–(B) of the [appendix](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/malmquist-finite-branching/EXCEPTIONAL.md) give
$$
 m(r,Dh/h)=O_\circ(1+\log r+\log^+T(r,h)),\qquad
 T(r,Dh)=O_\circ(1+\log r+T(r,h)).
 \tag{4}
$$
Consequently a negligible characteristic stays negligible on differentiating; this holds also for $\partial$. If $T(r,h)\le C T+\text{small}$ then $m(r,\partial h/h)$ is negligible, by $\log^+x\le\epsilon x+O_\epsilon(1)$. Fixed rational operations on functions of negligible characteristic preserve that property when defined, as does taking a root of a monic polynomial with such coefficients. These facts follow from the sum, product, inverse and monic root bounds in the same §1.

Assume henceforth independence. Choose the normalization above with any nonzero constant $L$ in other degrees. Direct differentiation eliminates the first derivative and gives
$$
 V=\partial Y,\qquad
 \partial V=L Y^n+\sum_{j=0}^{n-2} c_j Y^j,\qquad c_j\in K;
 \tag{5}
$$
indeed the right side is $A^3(P(AY+B)-D^2A\cdot Y-D^2B)$. The pair $Y,V$ is algebraically independent over $K$, $T(r,Y)=T+\text{small error}$ and $T(r,V)\le C T+\text{small}$ by (4). Also
$$
 m(r,Y),\ m(r,V)\quad\text{are negligible}.
 \tag{6}
$$
In fact $m(r,\partial V/Y)$ is negligible by writing the quotient as $(\partial V/V)(V/Y)$. On $|Y|\ge1$ divide (5) by $Y$ and then by $Y^{n-2}$ to bound $|L Y|$ by $|\partial V/Y|+\sum|c_j|$. This bounds $m(r,Y)$, and $m(r,V)\le m(r,Y)+m(r,V/Y)$ gives (6).

Work on a fixed finite normal cover $E_0/\mathcal M$ containing these functions, $A,B$ and the coefficients in (5). By a good base point we mean one where the finitely many required small data are unbranched, finite, and nonzero when needed, in all determinations. Their exceptional discrete base set has small integrated count by the poles, zeros and discriminants of the minimal equations, as in §2 of the first-order proof. An integrated base count $N_S$ counts each point of $S$ once with weight $\log(r/|z|)$ in $0<|z|\le r$, and weight $\log r$ at zero.

Even with multiplicity the poles of $Y$ over the excluded points contribute only a small quantity. Indeed at a point of the cover of index $b$ over the base, a pole of order $h$ gives $\partial^2Y$ pole order at most $h+2(b+a)$, where $a$ is the pole order of $A^2$ or zero. Hence either $nh\le h+2(b+a)$ or some coefficient $c_j$ has pole order at least $(n-j)h$. Summing gives the assertion. The same reasoning bounds the contribution of $V$ there: above a pole of $Y$ its pole order is at most $h+b+a$, and above a finite value it is at most $b+a$. At a good point where $Y$ is finite, $V$ is also finite. Indeed a first Puiseux term of exponent $\alpha\in(0,1)$ in the local time $x$ with $\partial x=1$ would give an uncancelled term of exponent $\alpha-2$ in $\partial^2Y$, whereas the polynomial right side is finite.

## 3. The generic-pole correspondence

At a good pole choose the local time $x$ with $\partial x=1$ and $x=0$ at the pole, using the indicated branch of $A$. Thus $dx/dz=A^{-2}$. Put
$$
 g=\gcd(n-1,2),\quad p=2/g,\quad e=(n-1)/g,\quad
 d=2p+2e=p(n+1),\quad \tau^e=x.
$$
Dominant balance gives a pole of order $p/e$ in $x$. In particular the set of good base poles is **frequent**, meaning that its integrated base count is not negligible, by (6) and the fixed degree of $E_0$.

For clarity write the formal pole expansion with its coefficients based at the pole center:
$$
 U=\tau^{-p}\sum_{k\ge0} u_k\tau^k,\quad
 u_0=\lambda,\quad L\lambda^{n-1}=p(p+e)/e^2,\qquad
 W=\frac{1}{e\tau^{e-1}}\frac{dU}{d\tau}.
 \tag{7}
$$
A small coefficient $h$ in the equation is Taylor-expanded as
$$
 \mathcal E_x h=\sum_{l\ge0}\frac{\partial^l h}{l!}\tau^{el}.
$$
At an actual good pole, evaluating the center data in its chosen determinations gives the ordinary Taylor expansions. The recursion for $u_k$, $k>0$, has divisor
$$
 (k-p)(k-p-e)-np(p+e)=(k+e)(k-d),
$$
after multiplying by $e^2$. This also shows that even if started in a further fractional power of $\tau$, no nonintegral indices occur: the first such coefficient would have zero right side and nonzero divisor. At $k=d$ there is a compatibility condition and $u_d=H$ is free. The condition belongs to $K$ for each fixed leading constant. If that constant occurs at a frequent set of poles, the condition must vanish identically, since zeros of a nonzero element of $K$ in any determination have small count. We then have $u_k\in K[H]$ with
$$
 \deg_H u_k\le\lfloor k/d\rfloor .
 \tag{8}
$$
This follows by induction: in each product the indices add up to at most $k$, with a loss $p(n-j)+el$ for a lower term $c_j$ and Taylor index $l$. At every actual pole of this type, $H$ takes its actual complex resonance value. No assertion of convergence for arbitrary formal parameters is needed.

For $e>1$ fix $\zeta=\exp(2\pi i/e)$. At each good base pole choose one point of the cover where $Y$ has a pole, and a determination of $\tau$. Continuation once around the pole replaces its series by $U(\zeta\tau,H)$. This is the germ of a conjugate $Y_*$ over $\mathcal M$ on $E_0$ by normality. There are finitely many choices of $\lambda,Y_*$. Retain a frequent set $S$ with common choices, and keep its selected points on the cover.

**Lemma.** For these choices, $U(\zeta\tau,H)$ is algebraic over the field generated by $U,W$ and $\mathcal E_x K$ in the formal Laurent series field $K(H)((\tau))$.

*Proof.* We first show that $Y,V,Y_*$ satisfy a nonzero polynomial relation over $K$. Otherwise take the $(m+1)^3$ monomials of degree at most $m$ in each. In their expansions at a pole the lowest possible exponent is at least $-C_0m$, $C_0=3p+e$. Choose a linear combination over $K$ vanishing formally to order at least $k_m=\lfloor m^{4/3}\rfloor$, for all $H$. The coefficients of the combination must themselves be Taylor-expanded; to keep the system linear over $K$, first apply **inverse Taylor translation** $\mathcal E_{-x}$ to the expansions of the monomials, leaving $\tau,H$ fixed. This is a valuation-preserving automorphism of the series field, inverse to $\mathcal E_x$, by the Leibniz and binomial formulas. Now the unknown coefficients are constants with respect to the formal variable. By (8), a coefficient of $\tau^j$ in a translated monomial has $H$-degree at most $(j+C_0m)/d$. So vanishing below $k_m$ takes $O((m+k_m)^2)=o(m^3)$ scalar linear conditions. Translate back after solving, to get the required nonzero formal polynomial with Taylor-expanded coefficients.

By independence this polynomial evaluated on $Y,V,Y_*$ gives a nonzero algebroid function $q_m$. Its characteristic is at most $C_1 m T+\text{small}_m$ with $C_1$ independent of $m$: the monomial degree bound gives this directly by factoring out the three pointwise maxima $\max(1,|Y|)^m$, etc., and similarly at poles; $Y_*$ has the characteristic of $Y$. At the chosen points over $S$, outside a further small base set for these finitely many coefficients, the order is at least $k_m/e$ in the base variable. In particular
$$
 \frac{k_m}{e [E_0:\mathcal M]}N_S(r)\le C_1 m T+\text{small}_m .
 \tag{9}
$$
Here and below estimates may omit an exceptional set of radii of finite length. To see the normalization, enlarge the cover to contain the coefficients. **All** lifts of the selected point have this order in the base variable since the formal vanishing identities hold in every determination. The sum of the indices over the selected point is at least the relative degree of the enlargement. Count zeros on this cover and use the characteristic bound for the reciprocal. The loss from omitted base points is small for fixed $m$. As $m/k_m\to0$, (9) contradicts frequency.

Take now a nonzero polynomial relation of the actual triple. It involves the third coordinate since $Y,V$ are independent. Substitute (7) and its continuation, Taylor-expanding the coefficients. If the resulting series is not zero, its first nonzero coefficient is a nonzero polynomial $b(H)\in K[H]$. At our actual poles, except for a further small set, $b$ must vanish at the actual resonance value. This is impossible for a nonzero constant, and otherwise there is a **fixed finite list** $H_1,\ldots,H_l\in K$ of roots by algebraic closure.

For each $H_i$ repeat the contact construction with the pair $U,W$ at $H=H_i$ (substitute this center value **before** inverse translation). There are $(m+1)^2$ unknowns and just $O(m+k_m)$ equations. The resulting functions on $Y,V$ are nonzero by independence. Sum their zero counts: on every lift of the chosen point at least one resonance value on the list is correct, since the factorization of $b$ specializes there. Thus (9) holds with a new fixed constant, again a contradiction. We have proved formal vanishing of the triple relation. The pair $U,W$ is algebraically independent over $\mathcal E_x K$ by the scaling below; hence the relation proves the lemma. $\square$

## 4. Autonomous scaling and the degree obstruction

Introduce independent variables $s,t,h$ and in (7) put
$$
 \tau=st,\qquad H=s^{-d}h.
$$
Apply $\mathcal E_{-x}$ to the center coefficients to put the observation point at fixed time; equivalently apply it before the substitution, holding $H$ fixed. Write
$$
 (\widehat U,\widehat W,\widehat U_*)=
 \big(s^p\mathcal E_{-x}U,\ s^{p+e}\mathcal E_{-x}W,\
      s^p\mathcal E_{-x}U(\zeta\tau,H)\big)
$$
with the substitutions understood. These are series in nonnegative powers of $s$ with Laurent series coefficients in $t$ over $K(h)$, by (8). Their leading terms are $U_0,W_0,U_0(\zeta t,h)$, where $(U_0,W_0)$ solves the autonomous system with potential term $LU_0^n$ only, in time $t^e$, with leading coefficient $\lambda$ and resonance coefficient $h$. Indeed every lower term carries a positive power of $s$ by the index loss in (8), and the leading autonomous data are constant under translation. Thus
$$
 W_0^2-\frac{2L}{n+1}U_0^{n+1}=C h,\qquad
 C=-2p(d-p)\lambda/e^2-2L\lambda^n\ne0 .
 \tag{10}
$$
This follows by differentiation and taking the constant coefficient in $t$. In particular $U_0,W_0$ are algebraically independent over $K$: $h$ is indeterminate and $U_0$ has a pole in $t$, hence is transcendental over $K(h)$. A nonzero polynomial relation between $U,W$ over $\mathcal E_x K$ would now give a nonzero polynomial relation between $U_0,W_0$ by translation and taking the lowest power of $s$ in the rescaled polynomial. This proves the independence used above.

Likewise the formal triple relation, after inverse Taylor translation, rescaling the three polynomial variables and clearing the lowest power of $s$, shows that $U_0(\zeta t,h)$ is algebraic over $K(U_0,W_0)$. We may specialize $h$ to a generic nonzero complex number and use $\mathbb C$ in place of $K$ in this last assertion. Indeed the three series have complex coefficients polynomial in $h$, so extract a nonzero polynomial relation over $\mathbb C$ by a basis of the finite span of the coefficients in $K$. A nonzero coefficient polynomial in the first two variables survives modulo (10) for all but finitely many values of $h$, since the distinct energy curves are irreducible and pairwise coprime.

Put $M=n+1$. The smooth projective model $C_0$ of
$$
 v^2=\frac{2L}{M}u^M+C h
$$
has the holomorphic differential $\omega=du/v$. We have two nonconstant maps $f_1,f_2$ from a common smooth projective curve to $C_0$, obtained from the field generated by the specialized $U_0,W_0,U_0(\zeta t),W_0(\zeta t)$; the last function is algebraic by (10). Their pullbacks of $\omega$ agree: both are $d(t^e)$ in the Laurent series parameter. The Laurent realization detects equality of these differentials since $dU_0/dt\ne0$.

Here is the obstruction when $n\ge4$ and $M\ne6$. The rational subspace
$$
 \ker\big(f_1^*-f_2^*:H^1(C_0,\mathbb Q)\longrightarrow
 H^1(\text{common curve},\mathbb Q)\big)
$$
contains, after complexification, the class of $\omega$. The rotation $(u,v)\mapsto(\xi u,v)$, $\xi=\exp(2\pi i/M)$, acts by a rational matrix. In complex cohomology each primitive $M$-th root is a simple eigenvalue: a basis of holomorphic forms is $u^{a-1}\omega$, $1\le a\le\lfloor(M-1)/2\rfloor$, giving eigenvalues $\xi^a$, and their complex conjugates supply the other half of cohomology. Since the $\xi$-eigenline lies in the complexified kernel, so does each Galois conjugate eigenline (solve the rational matrix eigen-equations over $\mathbb Q(\xi)$). No invariance of the kernel under rotation is needed.

Choose $1<a<M/2$ coprime to $M$. Such a choice exists since $M\ge5$, $M\ne6$, so Euler's totient exceeds two. Equality in cohomology for the two pullbacks of $u^{a-1}\omega$ is equality of holomorphic forms. Dividing by the common pullback of $\omega$ gives
$$
 \big(U_0(\zeta t)/U_0(t)\big)^{a-1}=1.
$$
But the leading ratio $\zeta^{-p}$ has order $e=(M-2)/\gcd(M-2,2)>a-1$. This proves the degree restriction.

## 5. The first deformation of quintic monodromy

In degree five write (5) as
$$
 \partial^2 Y=\tfrac34 Y^5+aY^3+bY^2+cY+q.
 \tag{11}
$$
Now $p=1,e=2,d=6$, $\zeta=-1$. We show $b=q=0$. If $b\ne0$ put $j=2$, $R=b$; if $b=0$ and $q\ne0$ put $j=0$, $R=q$. Set $\nu=5-j$.

In the $s$-expansion of $\widehat U$, all powers below $\nu$ are even, and the coefficient at $s^\nu$ is $R F$, where $F$ is the first variation of the autonomous equation
$$
 \ddot U=\tfrac34 U^5+\eta U^j
$$
at $\eta=0$, with leading and resonance data $\lambda,h$ held fixed and dots denoting differentiation in $t^2$. Only the formal variation modulo $\eta^2$ is meant. Indeed in the scaled recursion the lower terms with coefficients $a,b,c,q$ carry respectively the factors $s^2,s^3,s^4,s^5$. Taylor terms of positive order and the inverse translation carry additional powers of $s^2$. The first odd contribution therefore comes linearly from $R$, with no derivatives or other lower terms, giving precisely the stated linearized recursion. At the resonance the variation of the free coefficient is zero. Each term of $s$-degree $l$ has powers of $t$ congruent to $l-1$ modulo two by (7)–(8), since $d$ is even. Consequently
$$
 \widehat U_*+\widehat U=2R s^\nu F+O(s^{\nu+1}).
 \tag{12}
$$

The same leading-polynomial argument as in §4 implies that $F$ is algebraic over $K(U_0,W_0)$. Indeed in the rescaled triple polynomial make the invertible change of third variable $\widehat U_*=-\widehat U+2R s^\nu X$ over $K(s)$. Divide **after this substitution** by the lowest power of $s$ occurring in the polynomial. The resulting nonzero reduction at $s=0$ vanishes at $(U_0,W_0,F)$ by (12), and $U_0,W_0$ are independent. As before $F$ has complex Laurent coefficients polynomial in $h$, so it would be algebraic on a generic complex energy curve
$$
 v^2=u^6/4+E,\qquad E=C h\ne0.
$$

This is impossible. To first order, the conserved energy is
$$
 \dot U^2-U^6/4-\frac{2\eta}{j+1}U^{j+1}.
$$
Its first variation vanishes: it is constant in $t$ and odd under $t\mapsto-t$, because $U_0,W_0$ are odd and $F,\dot F$ even. Thus with $u=U_0,\ v=W_0$,
$$
 d(F/v)=\frac{u^{j+1}}{j+1}\frac{du}{v^3}.
 \tag{13}
$$
An algebraic primitive would give a rational one on the energy curve by taking normalized field trace (differentiation commutes with separable trace). But
$$
 3E\, u^{j+1}\frac{du}{v^3}
 =d(u^{j+2}/v)+(1-j)u^{j+1}\frac{du}{v}.
$$
For $j=0$ the remaining differential is nonzero holomorphic, hence not exact. For $j=2$ the differential $u^3du/v$ has double poles at the two points at infinity and is regular elsewhere. A primitive could have at most simple poles there and no other poles. It would be of the form $\alpha+\beta u$: a regular function on the smooth affine curve is $P(u)+Q(u)v$ with polynomials $P,Q$, and comparison at both infinities (or taking even and odd parts under $v\mapsto-v$) gives $Q=0,\deg P\le1$. Its derivative cannot equal $u^3du/v$. This contradiction proves the assertion.

## 6. Both signs and the remaining coefficients

In degree five let $u=Y^2$, so
$$
 \partial^2 u=(\partial u)^2/(2u)+\tfrac32u^3+2a u^2+2c u .
$$
At every good pole $u$ has a usual Laurent series in $x$: the odd indices in (7) vanish by the odd equation and even resonance index. Its leading terms are
$$
 u=\sigma/x-a(0)/2+O(x),\qquad \sigma=\pm1
$$
by comparison of the coefficients of $x^{-3},x^{-2}$; $a(0)$ denotes the center value. Put
$$
 H_\sigma=\partial u+\sigma(u^2+a u),\qquad
 R_\sigma=2c-a^2/2+\sigma\partial a.
$$
Then $H_\sigma$ is regular at poles of sign $\sigma$ and
$$
 \partial H_\sigma=H_\sigma^2/(2u)+(\sigma H_\sigma+R_\sigma)u.
 \tag{14}
$$

Both signs must occur frequently. Otherwise choose $\sigma$ so the opposite sign is infrequent. The characteristic of $H_\sigma$ is negligible: the proximity follows from (6), while poles over good points occur only at the infrequent opposite sign, with bounded order, and the excluded points contribute only a small quantity by §2. The same negligibility holds for $\partial H_\sigma$. But (14) then gives a polynomial equation for $u$ over functions of negligible characteristic. It is nontrivial since $H_\sigma\ne0$ by independence of $Y,V$. This would make $u$ and $Y$ negligible in characteristic, a contradiction.

At poles of sign $\sigma$, the coefficient of $x^{-1}$ in (14) gives $\sigma H_\sigma(0)+R_\sigma(0)=0$. The constant coefficient gives
$$
 \partial H_\sigma(0)=\partial H_\sigma(0)+\sigma\partial R_\sigma(0).
$$
Hence $\partial R_\sigma=0$ identically for both signs, since otherwise its zeros have small count. Thus $\partial^2 a=0$ and $c-a^2/4$ is constant.

In degree three write $\partial^2Y=2Y^3+aY+b$. At a good pole $Y=\sigma/x+O(x)$, $\sigma=\pm1$. Here use
$$
 H_\sigma=V+\sigma(Y^2+a/2),\qquad
 \partial H_\sigma=2\sigma YH_\sigma+b+\sigma\partial a/2 .
$$
Again $H_\sigma$ is regular at this sign; the same negligible-characteristic argument forces both signs to be frequent, since $H_\sigma\ne0$. At a pole of this sign $H_\sigma(0)=0$ by the displayed equation. Comparing the coefficients of $x$ gives $\partial b+\sigma\partial^2 a/2=0$ at the center. Thus $\partial b=\partial^2a=0$ identically.

In degree two write $\partial^2Y=6Y^2+a$. At a good pole (7) gives $Y=x^{-2}+O(x^2)$. The coefficient of $x^2$ gives $\partial^2a=0$ at the center (the coefficients involving the $x^4$ term of $Y$ cancel), hence identically by frequency.

In all cases $\ell=\partial a$ is constant and cannot be zero: otherwise the normalized equation would be autonomous, giving an algebraic first integral $V^2-2\int P_{\rm norm}(Y)\,dY=\mathrm{constant}$, contrary to independence. Set $Z=a/\ell$. This gives (2).

Finally in degrees two and three use respectively $Y=t^2 U(tZ)$, $t^5=\ell$, and $Y=tU(tZ)$, $t^3=\ell$, with $t$ now a nonzero constant. In degree five use $u=Y^2=tU(tZ)$, $2t^2=\ell$, to obtain
$$
 U''=\frac{(U')^2}{2U}+\frac32 U^3+4s U^2+2(s^2-\alpha)U,\quad
 s=tZ,\quad \alpha=-\gamma/t^2 .
$$
If the leading coefficient in (1) is constant and its coefficients meromorphic then $A$ is constant, $B$ meromorphic and $Z$ affine in $z$. By the classical Painlevé property of I, II and IV (see for instance the references in [Halburd–Kecker, §2](https://pure.port.ac.uk/ws/files/2953593/IL70_Article_Halburd_Kecker.pdf#page=5)), the resulting $U$ is meromorphic on the plane. Thus $y$ has at most one, one and two sheets respectively. Good poles in degree five have order $1/2$ in the base variable and occur frequently, so the last bound is exact. $\square$
