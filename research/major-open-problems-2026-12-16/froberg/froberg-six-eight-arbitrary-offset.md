# Arbitrarily many degrees beyond the power-ideal range for eight forms in six variables

**Theorem.** Fix any nonnegative integer $c$. Over a field of characteristic zero, the Hilbert function of the quotient of a six-variable polynomial ring by eight general forms of common degree $d$ agrees, for all sufficiently large $d$ depending on $c$, with the Fröberg series through degree
$$
                  \left\lfloor\frac{8(d-1)+1}{3}\right\rfloor+c.
$$
Only one generator has to depart from a power of a linear form for these ranks. This result is uniform in the sense that **every fixed number of extra degrees** is covered. No positive proportion of $d$ additional degrees or terminal equality is asserted here.

[Boij–Lundqvist, Theorem 3.1, Lemma 3.3 and Theorem 3.4](https://arxiv.org/pdf/2608.22823#page=6) determine the power-ideal Hilbert function, including the end of its agreement with the conjectural series. The earlier first-defect calculations in this project treat $c=1$ by three different perturbation tests. We use a related protected residue for syzygies, but not a square numerical minor. Our new argument degenerates the parameters of the seven fixed points, takes a scaled polynomial limit of an entire family of differential pairings, and uses uniqueness for a constant-coefficient differential equation plus an incidence bound.

## 1. The dimension to be removed

It suffices to work over $\mathbb C$, since ranks of polynomial matrices over generic characteristic-zero coefficients are field-independent. Put $S=\mathbb C[X_0,\ldots,X_5]$, with dual variables $Y_0,\ldots,Y_5$ acted on by differentiation. Use the convention $\binom{u}{5}=0$ for integer $u<5$. Fix $a\ge0$, and let $d\to\infty$ along the congruence with
$$
    a=3t-8d+6,\qquad s=t-d,\qquad m=s-a .
$$
For each fixed $a$, eventually $m\ge0$, $t<3d$, and $t<\lfloor 24(d-1)/7\rfloor$. The power formula of Boij–Lundqvist in degree $t$ is then the signed coefficient
$$
 E_t=\binom{t+5}{5}-8\binom{s+5}{5}+28\binom{t-2d+5}{5}
$$
plus precisely $L=\binom{a+5}5$. Indeed, in their sum (3.1) the $r=1$ row has upper arguments $a+5-kd$ and the $r=2$ row starts at $5t-16d+17<5$. The signed coefficient is strictly positive by the leading coefficient $[8^5-8\cdot 5^5+28\cdot2^5]/(3^5\,5!)>0$. Likewise for each of the finitely many intervening degrees from the first failure, and all earlier coefficients are positive by their lemma.

Choose a general power tuple $v_0^d,\ldots,v_7^d$, $v_0=X_0$, and put $B=S/(v_1^d,\ldots,v_7^d)$. For the map
$$
      v_0^d:B_s\longrightarrow B_t
$$
the kernel $K$ has dimension $L$, and write $C$ for the cokernel. To check the kernel count, the quotient by seven general powers in six variables has the positive truncated seven-form series (the monomial complete intersection has strong Lefschetz, and one adjoins a power of a general linear form). At $s,t$ it has the signed coefficients since both are below $\lfloor7(d-1)/2\rfloor$, the seven-power terminal degree. Equivalently use [Boij–Lundqvist, Table 1 and §3](https://arxiv.org/pdf/2608.22823#page=38) for this standard case. Therefore $\dim B_t-\dim B_s=E_t$.

It is enough that for every nonzero $k\in K$, the map
$$
      C^*\longrightarrow S_d^*,\qquad \Lambda\longmapsto k(\partial)\Lambda           \tag{1}
$$
have rank at least $L$. Here $C^*$ consists of dual degree-$t$ forms of multiplicity at least $s+1$ at the eight projective points $[v_i]$: in coordinates $v_i=X_0$, this says that each monomial has $Y_0$ exponent at most $d-1$. Thus (1) is well-defined independently of the representative for $k$. Its transpose is $U\mapsto Uk\bmod v_0^d B_s$ for $U\in S_d$. In $\mathbb P(K)\times S_d$, the incidence $Uk=0$ in $C$ therefore has dimension at most $L-1+\dim S_d-L<\dim S_d$. A general $U$ induces an injection from $K$ to $C$. Bordering the old rank block by an invertible $L\times L$ block of this induced map shows that $v_0^d+\epsilon U:B_s\to B_t$ has full column rank for general $\epsilon$: the first possible coefficient of the bordered determinant, of order $L$, is nonzero. This gives the desired rank.

The dimension $L$ argument is used at general points **only after** the construction below. The limiting points themselves do not have to have the predicted ranks.

## 2. A moving-curve chart with a regular seven-point collision

Take distinct nonzero parameters $\tau_i$, $1\le i\le7$. Use the algebra
$$
     A=\mathbb C[T]/\prod_{i=1}^7 (T-\tau_i),\qquad
     b_j=T^j-e_1T^{j-1}+\cdots+(-1)^j e_j\quad(0\le j\le6),
$$
where $e_i$ are elementary symmetric functions of the seven parameters and $b_0=1$. Let $\pi:A\to S_1$ take $b_j$ to $X_j$ for $j\le5$ and $b_6$ to zero. This projection has polynomial coefficients in the parameters in the monomial basis. We have $Tb_6=e_7$ in $A$, so $\pi(T^{-1})=0$ at the distinct nonzero parameters.

Set $p=b_0+\sum_{j=1}^5u_j b_j$, $p_i=p(\tau_i)$, and
$$
 L_u(w)=\prod_{i=1}^7(1-w\tau_i p_i)\ \pi\left(\frac{p}{1-wTp}\right).
$$
This is a polynomial in $w$ of degree at most five: in evaluation coordinates the factors clear the simple denominators, and the degree-six coefficient before projection is a multiple of $T^{-1}$. Its coefficients through degree five are polynomial in $u,\tau$ by formal expansion and monic reduction in $A$. At $u=0$ the product times the fraction before projection has coefficients $b_j$ through degree six, so $L_0(w)=\sum_{j=0}^5 w^j X_j$. At $w=0$ the point is $X_0+\sum u_j X_j$.

For $u$ near zero, the seven other nodes $z_i(u)=1/(\tau_i p_i)$ remain distinct. At each such parameter $L_u(z_i(u))$ is proportional to the projection of the corresponding evaluation idempotent and so remains on the **fixed** line of $v_i=L_0(1/\tau_i)$. Thus this really moves just the point $v_0$.

Put
$$
 R(u)=[w^m]\prod_{i=1}^7 (1-w\tau_i p_i)^{-(s+1)} L_u(w)^t.
$$
This is the residue at zero of the vector-valued rational differential
$$
 \frac{L_u(w)^t\,dw}{w^{m+1}\prod_{i=1}^7(1-w\tau_i p_i)^{s+1}} .
$$
The denominator degree $(m+1)+7(s+1)=5t+2$ ensures zero residue at infinity. Each other residue is divisible by $v_i^d$, since taking jets of order at most $s$ leaves at least $t-s=d$ undifferentiated factors. Thus $R(u)$ belongs to the degree-$t$ part of the ideal of the seven fixed powers. Its residue at zero is divisible by $L_u(0)^{t-m}=L_u(0)^{d+a}$. It follows that
$$
       k_\alpha=X_0^{-d}[u^\alpha]R(u)\in S_s,\qquad
       \alpha\in\mathbb N^5,\quad |\alpha|\le a,                   \tag{2}
$$
are $L$ candidates in $K$, using Taylor coefficients, not divided expressions in a variable quotient. They have polynomial coefficients in $\tau$ by the construction. At the common limit $\tau_i=0$, the algebra becomes $\mathbb C[T]/T^7$, and $L_u$ becomes
$$
     \sum_{j=0}^5 \ell_j X_j,\qquad
     \ell_j=[T^j]\frac{1+\sum_{i=1}^5u_iT^i}
                            {1-wT(1+\sum_{i=1}^5u_iT^i)} .
                                                               \tag{3}
$$
Here $\ell_0=1$, $\ell_1=w+u_1$, $\ell_j(w,0)=w^j$. The prefactor of $L_u^t$ in $R$ tends to one.

## 3. A whole cokernel family

Take $b=2a$ and $e=\lceil(a+2+5b)/2\rceil$. For sufficiently large $d$ put
$$
      M=s+1-3e,\qquad N=d-1-b,
$$
so $M\ge1$ and $N\ge e$. Let $\Delta'=\det(Y_{i+j+1})_{0\le i,j\le2}$. Its vanishing order is three at $[v_0]$ and at least two at each other marked point by the rank-one Hankel evaluation.

There is a product $B_\tau$ of $M+N$ hyperplanes through five of the eight points each, with exactly $M$ passing through $[v_0]$ and at most $N-e$ omitting any one of the other points. Indeed each row omits three labels. Label zero is omitted $N$ times and the other labels require $3M+2N$ omissions in total. This fits because
$$
         3M+2N\le7(N-e)\quad\Longleftrightarrow\quad
         a+2+5b\le2e .
$$
Choose any nonnegative integral counts within the bounds having this sum. Concatenate the omission stubs with equal labels consecutive and send them cyclically to $M+N$ rows; each row receives three distinct labels. On the curve $L_0(w)$ each hyperplane is given by the polynomial with the prescribed five roots, normalized as $w\prod_{i\in I}(1-\tau_i w)$ if it passes through zero and $\prod_{i\in I}(1-\tau_i w)$ otherwise. Its coefficients are the coefficients of the linear form on dual coordinates.

For every homogeneous polynomial $Z$ of degree $b$ in six dual variables we now have
$$
 \Lambda_\tau(Z)=B_\tau(\Delta')^e Z\in C^*,\qquad
 \Lambda_0(Z)=Y_0^N Y_1^M(\Delta')^e Z .                         \tag{4}
$$
In fact the total degree is $t$, and the multiplicity at zero is at least $M+3e=s+1$, elsewhere at least $M+N-(N-e)+2e=s+1$. The last expression in (4) denotes the limit, not a generic-rank assertion at the collision.

## 4. The scaled differential limit

Work at the collision $\tau=0$. Let $y=(y_1,\ldots,y_5)$, $y'=(y_2,\ldots,y_5)$. For the multi-index $\alpha$ in (2), consider the polynomial-valued map
$$
     \mathcal A_{d,\alpha}(Z)(y)=
       \frac{d!}{t!\,M^{\alpha_1}}\,
       k_\alpha(\partial)\Lambda_0(Z)(1,y_1/M,y').
$$
The row factors are nonzero and the substitutions lose no information for homogeneous polynomials. Put $q=m-M=3e-a-1$. In (3) set $u_1=0$ to define $\ell'_j=\ell_j(w,0,u_2,\ldots,u_5)$ for $2\le j\le5$. We claim the coefficientwise limit is
$$
 \mathcal A_\alpha(Z)=
 [u^\alpha w^q]\exp((y_1+u_1)/w)\,
       \Delta'(w,y'+\ell')^e Z(1,w,y'+\ell').                    \tag{5}
$$
In this notation $\Delta'$ uses the five arguments $Y_1,\ldots,Y_5$. All outputs have bounded ordinary degree in $y$, depending only on $a$, so (5) is a limit of maps between fixed finite-dimensional spaces. The exponential is expanded in nonpositive powers of $w$.

Here are details. Split $Z$ linearly into terms $Y_0^{b-f} Z_f(Y_1,\ldots,Y_5)$, $\deg Z_f=f$. The corresponding witness is $Y_0^{d-1-f}V(Y_1,\ldots,Y_5)$ with
$$
         V=Y_1^M(\Delta')^e Z_f,\qquad \deg V=s+1+f .
$$
Write $\hat y=(y_1/M,y')$, $\hat u=(u_1/M,u_2,\ldots,u_5)$, and $\hat\ell=(\ell_1,\ldots,\ell_5)(w,\hat u)$. Expanding (2) at the collision and performing the derivatives gives exactly
$$
 [u^\alpha w^m]\sum_{|\gamma|\le s}
        \frac{d!\,(d-1-f)_{\underline{n}}}{(d+n)!}
        \frac{\hat\ell^\gamma}{\gamma!}
        (\partial^\gamma V)(\hat y),\qquad n=s-|\gamma| .         \tag{6}
$$
The falling factorial is zero if too many derivatives are taken. Indeed the $X_0$ exponent in the undivided residue is $d+n$, and after division and differentiation one gets the indicated falling factorial. The factor $M^{-\alpha_1}$ has been absorbed into $\hat u$.

In (6) only bounded $n$ occur. Every monomial of $\ell_i$, $i\ge1$, has positive total degree in $(w,u)$ and weighted degree $i$ with weights $1$ on $w$ and $j$ on $u_j$. Hence an extracted term satisfies
$$
 |\gamma|\le m+|\alpha|\le s,\qquad
 \sum_{i=1}^5 i\gamma_i=m+\sum_{j=1}^5j\alpha_j .
$$
Also $\sum_{i\ge2}\gamma_i\le3e+b$ from $V$, so $0\le n\le a+4(3e+b)$ and the output degree $n+1+f$ is bounded. The factorial multiplier in (6) tends to one for each such $n$.

To justify replacing the multipliers by one even in the presence of cancellations, use a variable $z$ recording the output degree. The sum without the multipliers for a *single* $n$ is
$$
 [u^\alpha w^m z^{n+1+f}]V(z\hat y+\hat\ell).
$$
This is Taylor's formula; terms $|\gamma|>s$ do not contribute by the degree bound just proved. The large first-coordinate power, after removing $w^M$, is
$$
 \left(1+\frac{z y_1+u_1}{Mw}\right)^M
   \ \longrightarrow\ \exp((z y_1+u_1)/w).
$$
All other factors are of bounded degrees and converge coefficientwise to the corresponding substitutions with first coordinate $w$ and remaining coordinates $z y'+\ell'$. Only finitely many terms of the negative-power expansion contribute to $[w^q]$. Thus each individual output degree has a finite limit; replacing the multipliers is justified. Summing over $n$, setting $z=1$ and recombining the terms of $Z$ gives (5).

## 5. No bad combination in the limit

Fix any nonzero vector $(c_\alpha)_{|\alpha|\le a}$ over $\mathbb C$. Let
$$
 C_0(w,y')=\Delta'(w,y_2+w^2,y_3+w^3,y_4+w^4,y_5+w^5),
 \qquad
 Z_0(w,y')=Z(1,w,y_2+w^2,\ldots,y_5+w^5).
$$
The first polynomial has degree exactly five in $w$: its matrix is the sum of the $Y_1=0$ Hankel matrix in $y'$ and $w(1,w,w^2)^\top(1,w,w^2)$, so only one column from the added matrix contributes; the $w^5$ coefficient is $-y_2^2$.

There is a nonzero constant-coefficient differential operator $D_c$ in $y'$ over $\mathbb C(w)$, of order at most $a$, with Laurent polynomial coefficients whose pole order at zero is at most $a$, such that
$$
 \sum_\alpha c_\alpha\mathcal A_\alpha(Z)=
     [w^q]\,e^{y_1/w}\,D_c(C_0^e Z_0).                            \tag{7}
$$
Explicitly, on an arbitrary polynomial $H$ it acts by
$$
 D_c H=\sum_\alpha c_\alpha [u^\alpha]\, e^{u_1/w}
       H\bigl(y'+(\ell'_j-w^j)_{j=2}^5\bigr).
$$
The four increments have zero constant term in $u'=(u_2,\ldots,u_5)$ and invertible triangular linear part over $\mathbb C(w)$, with ones on the diagonal by (3). For any fixed $\beta=(\alpha_2,\ldots,\alpha_5)$ the combined coefficient of the jet $[u'^\beta]$ is $\sum_i c_{(i,\beta)} w^{-i}/i!$; these coefficients cannot all vanish as the $c_\alpha$ are constants. The invertible change on truncated jets (or its triangular action by ordinary degree) proves nonvanishing of $D_c$. Taylor expansion gives the order and pole bounds and verifies (7).

The differential result $P=D_c(C_0^e Z_0)$ is divisible in Laurent polynomials by $C_0^{e-a}$ by Leibniz's rule. More precisely $w^a P$ is divisible by $C_0^{e-a}$ in ordinary polynomials. Thus if $P\ne0$ its largest $w$ exponent is at least
$$
                5(e-a)-a\ge 3e-a-1=q
$$
by $2e\ge5a-1$. As $P$ does not involve $y_1$, every coefficient of $w^j$ with $j\ge q$ appears separately in (7) as the coefficient of $y_1^{j-q}$ multiplied by $(j-q)!$ when recovering it. Consequently the kernel in (7) is exactly the kernel of $Z\mapsto D_c(C_0^e Z_0)$.

To lower-bound the rank, put $r=\operatorname{ord}D_c\le a$. Choose a complex linear coordinate $v$ on the four-dimensional $y'$ space such that the coefficient of $\partial_v^r$ in $D_c$ is nonzero over $\mathbb C(w)$; the principal symbol is not identically zero, so a constant complex direction suffices. If $r>0$, any polynomial $H$ over $\mathbb C(w)$ satisfying $D_cH=0$ and divisible by $v^r$ is zero: write the equation as a recurrence for the coefficient of $v^{j+r}$ from coefficients up to $v^{j+r-1}$, starting at $j=0$. If $r=0$ the operator itself is invertible over this field.

Now $Z\mapsto Z(1,w,y')$ identifies homogeneous degree-$b$ forms with all polynomials of total degree at most $b$ in five variables. Take the subspace of $Z(1,w,y')$ divisible simply by $v(y')^r$. Its translate $Z_0$ is divisible by $(v(y')+v(w^2,w^3,w^4,w^5))^r$. The same recurrence applies on this **translated** hyperplane, because its translation is a constant over $\mathbb C(w)$ and $D_c$ has constant coefficients in $y'$. Therefore $D_c(C_0^e Z_0)=0$ implies $C_0^e Z_0=0$ and hence $Z=0$ on this subspace. Its dimension is
$$
          \binom{b-r+5}{5}\ \ge\ \binom{a+5}5=L .
$$
This proves the required rank lower bound for every nonzero linear combination of the limiting maps.

## 6. Transfer back and conclusion

For every sufficiently large admissible $d$, every nonzero linear combination of the maps $\mathcal A_{d,\alpha}$ already has rank at least $L$. Otherwise along an unbounded subsequence choose bad coefficient vectors of Euclidean norm one, take a converging subsequence, and use (5) and the closed condition of rank $<L$ on the fixed finite-dimensional spaces. The limiting nonzero coefficient vector contradicts §5.

At each such fixed $d$ the property persists for the maps before collision at all $\tau$ sufficiently near zero, since their entries depend polynomially on $\tau$ and again the bad coefficient vectors can be normalized to the compact unit sphere. The harmless changes of scale in §4 can now be undone. Thus every nontrivial combination of the candidates (2), when applied by differentiation to the family (4), has rank at least $L$.

The open conditions on the power ranks from §1 hold for a Zariski dense set of our distinct nonzero parameters: eight general points in projective five-space lie on a rational normal quintic, and a projective change of variables and reparametrization give the slice $z_0=0,\ z_i=1/\tau_i$ with finite distinct other nodes (see the rational-normal-curve use in [Boij–Lundqvist, §2](https://arxiv.org/pdf/2608.22823#page=3)). Thus choose such parameters also sufficiently near the collision. No nontrivial combination of (2) is zero in $B_s$, or it would differentiate every witness (4) to zero. Consequently these candidates are a basis of $K$. Their ranks on the witness family give precisely the bound required in (1). Section 1 now supplies a perturbation with the desired degree-$t$ rank.

For clarity on the lower bound on quotient dimension, the Fröberg lexicographic lower bound, together with the previously established coefficients, applies degree by degree. Alternatively, in degrees $t<3d$ considered here the Koszul pair map on the eight general forms is injective: specialize in two disjoint triples of variables, each with its three pure powers and a balanced extra degree-$d$ monomial. Each four-form factor has homology only in indices zero and one by the regular sequence, with its index-one homology starting in degree $2d-\lceil d/3\rceil$ by the monomial annihilator. Tensoring shows index-two homology zero below $4d-2\lceil d/3\rceil\ge3d$ for large $d$. There is no index-three term below $3d$, so openness gives pair injectivity; Euler characteristic gives the signed coefficient as a lower bound. For the one-perturbation family, full column rank on $B_s$ itself already gives exact dimension.

Finally in the first $c$ degrees beyond the power range the parameter $a$ belongs to the fixed finite set $0,\ldots,3c-1$ (no extra degree is needed if $c=0$). Apply the argument to those finitely many $a$ and take a common sufficiently large degree threshold. For any one $d$ above it, all required ranks are nonempty open conditions on the irreducible family of seven powers and an arbitrary eighth generator. Earlier degrees are supplied by the pure-power specialization and the same lower bounds. The finite intersection is nonempty, proving the theorem.
