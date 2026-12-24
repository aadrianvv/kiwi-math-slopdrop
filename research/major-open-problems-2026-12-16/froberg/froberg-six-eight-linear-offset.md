# A linear interval beyond the power-ideal range for eight forms in six variables

**Theorem.** Over a field of characteristic zero, the Hilbert function of the quotient of a six-variable polynomial ring by eight general forms of common degree $d\ge100$ agrees with the Fröberg series through degree
$
                  \left\lfloor\frac{8d-6+(d-3)/72}{3}\right\rfloor.
$
Only one generator has to depart from a power of a linear form for these ranks. This is a linear gain $d/216+O(1)$ over the end of agreement for powers. It is not a terminal-rank or full-series assertion.

[Boij–Lundqvist, Theorem 3.1, Lemma 3.3 and Theorem 3.4](https://arxiv.org/pdf/2608.22823#page=6) determine the power-ideal Hilbert function, including the end of its agreement with the conjectural series. The earlier first-defect calculations in this project treat one extra degree by three different perturbation tests. We use a related protected residue for syzygies, but not a square numerical minor. Our new argument degenerates the parameters of the seven fixed points, uses exact finite-degree interpolation on a family of differential pairings, and applies an incidence bound. No asymptotic approximation of the individual pairings is used.

## 1. The dimension to be removed

It suffices to work over $\mathbb C$, since ranks of polynomial matrices over generic characteristic-zero coefficients are field-independent. Put $S=\mathbb C[X_0,\ldots,X_5]$, with dual variables $Y_0,\ldots,Y_5$ acted on by differentiation. Use the convention $\binom{u}{5}=0$ for integer $u<5$. Fix $d\ge100$ and a degree $t$ with
$$
    0\le a=3t-8d+6\le(d-3)/72,\qquad s=t-d,\qquad m=s-a .
$$
Thus $m\ge0$, $t<3d$, and $t<\lfloor 24(d-1)/7\rfloor$. The power formula of Boij–Lundqvist in degree $t$ is then the signed coefficient
$$
 E_t=\binom{t+5}{5}-8\binom{s+5}{5}+28\binom{t-2d+5}{5}
$$
plus precisely $L=\binom{a+5}5$. Indeed, in their sum (3.1) the $r=1$ row has upper arguments $a+5-kd$ and the $r=2$ row starts at $5t-16d+17<5$. The signed coefficient is strictly positive: $t+1>2.65d$ and $s+5<1.73d$, so $(t+1)^5>8(s+5)^5$. Earlier degrees not in our interval are already positive by their lemma.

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

Take $b=13a$ and $e=33a+1=(a+2+5b)/2$. Put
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

## 4. Reduction at the collision to a three-variable coefficient array

Our task is to show that **every** nontrivial constant linear combination of (2) gives rank at least $L$ in the map $Z\mapsto k(\partial)\Lambda_0(Z)$ at the collision. We work first with a weight-homogeneous combination, using weight $j$ on $X_j,Y_j$ and weight 1 on $w$. In (3) make the triangular parameter change
$$
      (1+\textstyle\sum_{j=1}^5u_jT^j)^{-1}
          =1-\xi T-\sum_{j=2}^5 b_j' T^j \pmod{T^6}.
$$
The new parameters have the same respective weights, linear part the identity, and preserve the ordinary degree-$a$ jet space by an invertible linear change of its coordinates. Now $\ell_j$ is the $T^j$ coefficient of
$$
       \frac1{1-(w+\xi)T-\sum_{j=2}^5b_j'T^j}.
$$
Evaluate this last expression at $\xi=0$ when denoting its coefficients by $l_j$. A jet $(h_1,i,j,h_4,h_5)$ of order at most $a$ means
$$
     X_0^{-d}[w^m\xi^{h_1}(b'_2)^i(b'_3)^j(b'_4)^{h_4}(b'_5)^{h_5}]
        \left(\sum_{q=0}^5 \ell_q X_q\right)^t .
$$
Taking the $\xi$ coefficient simply replaces $[w^m]$ by $\binom{m+h_1}{h_1}[w^{m+h_1}]$ at $\xi=0$; absorb this nonzero factor into the coefficients of the combination. The weight of the jet is $m+h_1+2i+3j+4h_4+5h_5$.

Among the nonzero coefficients of our weight-homogeneous combination take the lexicographically smallest $(h_5,h_4)=(c_5,c_4)$. On this part $R=h_1+2i+3j$ is fixed, $0\le R\le3a$. Thus $h_1$ is determined by $i,j$; denote the remaining coefficients by $c_{ij}$, not all zero. For each
$$
 p_4,p_5\in[a,2a],\quad \ell\in[10a,11a],\quad
 r\in[0,a],\quad \rho\in[2a,5a]                              \tag{5}
$$
(all integer), take the input
$$
 Z=Y_0^{b-f}Y_5^{p_5}Y_4^{p_4}
     Y_1^{\ell-2\rho}Y_2^{\rho-2r}(Y_1Y_3-Y_2^2)^r,
       \qquad f=p_4+p_5+\ell-\rho .
$$
All exponents are nonnegative, $f\le13a=b$, and the weight is $5p_5+4p_4+\ell$.

Here is the factorial rule for the action on (4). Write the witness as $Y_0^{d-1-f}V(Y_1,\ldots,Y_5)$, where $\deg V=s+1+f$. Set $Y_0=1$ after applying the differential operator, an injective substitution on homogeneous outputs. For output ordinary degree $O$ in $Y_1,\ldots,Y_5$, the action of a jet, multiplied by $d!/t!$, is the degree-$O$ part of
$$
 [w^{m+h_1}(b'_2)^i(b'_3)^j(b'_4)^{h_4}(b'_5)^{h_5}]
        V(Y_1+l_1,\ldots,Y_5+l_5)
$$
multiplied by
$$
        \frac{d!\,(d-1-f)!}{(d-O)!\,(d+O-1-f)!}.                \tag{6}
$$
We use this formula for $1+f\le O\le d$. Indeed, if $\gamma$ is the derivative index away from $X_0$ then $s-|\gamma|=O-1-f$. The undivided residue has $X_0$ exponent $d+O-1-f$, and differentiation in $Y_0$ supplies the ratio $(d-1-f)!/(d-O)!$. The remaining Taylor coefficients yield precisely the displayed substitution.

The largest possible $Y_5$ exponent in the output is $e+p_5-c_5$, since $l_5$ is the only $l_q$ containing $b'_5$, and its coefficient is one. At that exponent the leading $Y_5$ term of $(\Delta')^e$ supplies $(Y_1Y_3-Y_2^2)^e$ after removing $Y_5^e$, independent of $Y_4$. Consequently the largest possible $Y_4$ exponent there is $p_4-c_4$. At this pair of exponents only the chosen part of the jet combination contributes, with common nonzero factor $\binom{e+p_5}{c_5}\binom{p_4}{c_4}$. This follows also directly on the differential side: to use only $c_5$ derivatives in $Y_5$, all must supply the $b'_5$ terms; then $b'_4$ must come from $l_4$.

Suppress these common factors. Put
$$
 u=e+r,\qquad A=M+\ell-2\rho,\qquad B=\rho-2r,
 \qquad N_0=(1+x)(1+y)-(1+z)^2 .
$$
At the leading $(Y_5,Y_4)$ pair the remaining array, before (6), is the appropriate coefficients of
$$
 \mathcal P_\rho(x,z,y)=
 \sum_{i,j}\frac{c_{ij}}{i!\,j!}(\partial_z+2\partial_y)^i\partial_y^j
           \big((1+x)^A(1+z)^B N_0^u\big).                    \tag{7}
$$
Specifically a row $Y_1^{n-\sigma+D}Y_2^{\sigma-2D}Y_3^D$ of remaining degree $n=e+h'$ corresponds to the coefficient of $x^{n-\sigma+D}z^{\sigma-2D}y^D$, where
$$
       \sigma=a+1+\ell-R-h',\qquad
       O=2e+h'+p_4+p_5-c_4-c_5 .
$$
Indeed $l_1=w,\ l_2=w^2+b'_2,\ l_3=w^3+2wb'_2+b'_3$. Substitute $Y_1=wx,Y_2=w^2 z,Y_3=w^3 y,b'_2=w^2 U,b'_3=w^3 V'$. The scaled shifts act by $z\mapsto z+U,y\mapsto y+2U+V'$, giving (7). The remaining input weight is $M+4e+\ell$; subtracting $m+R$ forces $n+\sigma=e+a+1+\ell-R$. In particular no rows of other weights occur.

## 5. Interpolation cancels earlier layers

Fix $p_4,p_5,\ell,r$ as in (5), and a desired layer $h\in[a,2a]$. We will combine the inputs indexed by $\rho$ to obtain zero in the leading $(Y_5,Y_4)$ pair at **all** layers $h'<h$, and a controlled vector at layer $h$.

For $h'\le h$ with $n=e+h'\ge0$, the leading pair satisfies $1+f\le O\le72a+2\le d$; indeed $O\ge e$ and $f\le13a$. Define
$$
      D_0=d+2e-c_4-c_5-1-\ell.
$$
The last factorial in (6) is $(D_0+\rho+h')!$. Rescale the input indexed by $\rho$ by $(D_0+\rho+h)!/(d-1-f)!$; the resulting entries on layer $h'$ are, up to a nonzero row factor independent of $\rho,r$, the coefficients in (7) multiplied by
$$
                (D_0+\rho+h)_{\underline{h-h'}} .               \tag{8}
$$
Underlining denotes a falling factorial. These entries are polynomial in $\rho$ of degree at most $h-r+a\le3a$. In fact $N_0^u$ has lowest ordinary degree $u$, and (7) uses derivatives of order at most $a$. Thus at input degree $n+i+j$ at most $h'-r+i+j$ degrees can come from the two binomial powers, giving the polynomial degree bound before (8); if negative the term is absent. We may use generalized binomial coefficients, including at negative integer exponents, as formal expansions at the origin. Consequently the $3a+1$ allowed $\rho$ values realize evaluation at **any** $\rho_*$ by the same linear combination on all these layers.

To choose $\rho_*$ introduce the nonzero polynomial
$$
 H(Z',S')=\sum_{i,j}\frac{c_{ij}}{i!\,j!}
   \sum_{\nu=0}^i\binom i\nu 2^\nu
     (Z'-2S')_{\underline{i-\nu}} (S')_{\underline{j+\nu}} .    \tag{9}
$$
It is nonzero because the highest-degree part of each inner sum is $(Z')^i(S')^j$ by the binomial theorem, and the total degree is at most $a$. To see its role, expand
$$
 (1+x)^A(1+z)^B N_0^u =
 \sum_{q=0}^{u}(-1)^{u-q}\binom uq
       (1+x)^{A+q}(1+z)^{B+2u-2q}(1+y)^q.
$$
For each summand the specified row coefficient after the operator (7) equals the original row coefficient times
$$
             H(\rho+2e-\sigma,q-D).
$$
Indeed, a derivative of order $l$ changes the coefficient of degree $k$ of $(1+z)^b$ by the factor $(b-k)_{\underline l}$, an identity including zero coefficients. Here the two residual exponents are $B+2u-2q-(\sigma-2D)=\rho+2e-\sigma-2(q-D)$ and $q-D$.

Put $Z_*= -d-a+c_4+c_5+R$, and let $k$ be the least nonnegative integer for which $H(Z_*+k,S')$ is not the zero polynomial in $S'$. We have $k\le a$. Evaluate the interpolated entries at
$$
                   \rho_*=k-D_0-h.
$$
For $h-h'>k$ expression (8) vanishes. For $1\le h-h'\le k$ the argument $\rho_*+2e-\sigma=Z_*+k-(h-h')$ makes (9) identically zero. This proves cancellation of every smaller layer.

At $h'=h$ write $H(Z_*+k,S')=\sum_{j=0}^p h_j(S')_{\underline j}$ with $h_p\ne0$, $0\le p\le a$. The remaining row coefficients are exactly those of
$$
    \sum_{j=0}^p h_j (u)_{\underline j}
             (1+x)^{A+j}(1+z)^B N_0^{u-j},                    \tag{10}
$$
where $A,B$ are now evaluated at $\rho_*$. This follows by applying $\partial_y^j$ to the binomial expansion: it supplies $(q-D)_{\underline j}$ on the specified row, while $\partial_y N_0=1+x$. In particular $p$ and the $h_j$ depend only on the chosen combination and the common parameters, not on $r$.

## 6. The coefficient degree lemma

Let $g,v,n,\sigma$ be integers with $0\le v\le g$, $n=g+v$, $2v\le\sigma\le n$. For arbitrary integer exponents $U,V$, and $0\le D\le\lfloor\sigma/2\rfloor$, put
$$
      I=(n-\sigma+D,\ \sigma-2D,\ D),\quad L_0=x-2z+y .
$$
Then the ratio
$$
       \frac{[x^{I_1}z^{I_2}y^{I_3}] (1+x)^U(1+z)^V N_0^g}
            {[x^{I_1}z^{I_2}y^{I_3}]L_0^n}
$$
is a polynomial in $D$ of degree exactly $v$, with leading coefficient
$$
           \frac{g!}{n!}\binom{g+1/2+U+V}{v}.                  \tag{11}
$$
It is nonzero by the half-integer upper argument.

**Proof.** Replace $z$ by $-z/2$ in both numerator and denominator. Then $L_0$ becomes $x+z+y$ and $N_0$ becomes $x+z+y+xy-z^2/4$. Denote by $P_i$ the homogeneous degree-$i$ part of $(1+x)^U(1-z/2)^V$. The contribution from $k$ quadratic factors, $0\le k\le v$, is
$$
  \binom gk\frac{(g-k)!}{n!}
   \left[P_{v-k}(\partial)\,\mathcal Q^k G_D\right]_{X=Z=Y=0},
 \quad
 \mathcal Q=\partial_X\partial_Y-\tfrac14\partial_Z^2,
 \quad
 G_D=(1+X)^{I_1}(1+Z)^{I_2}(1+Y)^{I_3}.
$$
Indeed, a monomial of degree $v+k$ in $(xy-z^2/4)^k P_{v-k}$ times $(x+z+y)^{g-k}$ contributes the product of the corresponding falling factorials of $I$, times $(g-k)!/n!$, in the coefficient ratio.

Write $\mathcal R=(1+X)(1+Y)-(1+Z)^2$. Expand
$$
 G_D=\sum_{\xi=0}^D\binom D\xi\,\mathcal R^\xi
                   (1+X)^{n-\sigma}(1+Z)^{\sigma-2\xi}.
$$
For $H$ homogeneous of degree $N-2\xi$ in the translated variables $1+X,1+Z,1+Y$, differentiation gives
$$
 \mathcal Q(\mathcal R^\xi H)=
     \xi(N-\xi+1/2)\mathcal R^{\xi-1}H+\mathcal R^\xi\mathcal QH .
$$
Here $\mathcal Q\mathcal R=3/2$, the quadratic expression on the first derivatives of $\mathcal R$ is $\mathcal R$ itself, and the cross term uses Euler's identity. Thus each $\mathcal Q$ removes at most one $\mathcal R$, so $\xi>v$ contributes zero after applying the remaining $v-k$ derivatives at the origin. This proves polynomiality, using the fixed finite sum through $\xi=v$ and the vanishing of $\binom{D}{\xi}$ for $\xi>D$.

For $\xi=v$ each application must remove a factor. The resulting multiplier is $(v)_{\underline k}(n-v+1/2)_{\underline k}$. The final derivatives give $(v-k)!\,P_{v-k}(1,-2,1)=(v-k)!\binom{U+V}{v-k}$ because $\mathcal R$ has linear term $X-2Z+Y$ and the remaining translated factor has constant coefficient one. Multiplying by the leading coefficient $1/v!$ of $\binom Dv$ and summing gives
$$
        \frac{g!}{n!}\sum_{k=0}^v
             \binom{g+1/2}k\binom{U+V}{v-k},
$$
which is (11) by the binomial theorem. $\square$

## 7. Rank and genericity

At the chosen layer $h$ in (10), $n=e+h$ and $\sigma=a+1+\ell-R-h$ satisfy $6a+1\le\sigma\le11a+1\le n$. For the $j$ term set $g=u-j$, $v=h-r+j$, $U=A+j$, $V=B$. Then $0\le v\le3a$, $g\ge32a+1$, so §6 applies. Dividing by the same nonzero row factors for all $r$ at this layer (including the coefficient of $L_0^n$), the vector indexed by $D$ is a polynomial of degree **exactly** $h-r+p$, by the unique highest-degree term in (10) and (11). The $a+1$ choices of $r$ give different degrees, and the available $D$ include $0,\ldots,3a$, so these vectors are linearly independent. The lower layers have been canceled. The $a+1$ choices of $h$ therefore give at least $(a+1)^2$ independent images in the leading $(Y_5,Y_4)$ pair.

For clarity, the complete triangular order is as follows.

* For a weight-homogeneous jet combination, each choice of $(p_5,p_4)$ has no output pair lexicographically above $(e+p_5-c_5,p_4-c_4)$. On that pair the $a+1$ choices of $\ell$ give distinct residual weights, and for each we just proved independence by the **least** surviving $h$. Thus, using the **greatest** output pair first, the three further parameters give at least $(a+1)^5$ independent images.
* For a general nonzero jet combination, take its highest-weight part. The inputs realizing the preceding rank bound are weight-homogeneous, including the $\rho$ interpolations. The part under consideration gives the least output weight on each such input, since the fixed factor $Y_0^N Y_1^M(\Delta')^e$ is weight-homogeneous. These least-weight images are already independent. Looking at the least weight of any putative nonzero relation then proves the same rank for the full combination.

Thus every nontrivial combination has rank at least $(a+1)^5\ge\binom{a+5}5=L$. This includes $a=0$.

At each fixed $d,t$ the bound persists for all $\tau$ sufficiently near the collision: otherwise choose bad coefficient vectors in the original coordinates (2), normalized to the compact complex unit sphere, and pass to a convergent subsequence. The matrix entries of the action on (4) are polynomial in $\tau$, and the condition of rank $<L$ is closed, a contradiction at zero.

The power-rank conditions from §1 hold for a Zariski dense set of our distinct nonzero parameters: eight general points in projective five-space lie on a rational normal quintic, and a projective change of variables and reparametrization give the slice $z_0=0,\ z_i=1/\tau_i$ with finite distinct other nodes (see [Boij–Lundqvist, §2](https://arxiv.org/pdf/2608.22823#page=3)). Thus choose such parameters also sufficiently near the collision. No nontrivial combination of (2) is zero in $B_s$, or it would differentiate every witness (4) to zero. Consequently these candidates are a basis of $K$. Their ranks on the witness family give precisely the bound required in (1). Section 1 supplies the perturbation with the desired degree-$t$ rank.

For the generic lower bound in these degrees $t<3d$, the Koszul pair map on the eight general forms is injective: specialize in two disjoint triples of variables, each with its three pure powers and a balanced extra degree-$d$ monomial. Each four-form factor has homology only in indices zero and one by the regular sequence, with its index-one homology starting in degree $2d-\lceil d/3\rceil$ by the monomial annihilator. Tensoring shows index-two homology zero below $4d-2\lceil d/3\rceil\ge3d$. There is no index-three term below $3d$, so openness gives pair injectivity; Euler characteristic gives the signed coefficient as a lower bound. For the one-perturbation family, full column rank on $B_s$ itself already gives exact dimension.

For each fixed $d$ all required degree ranks are nonempty open conditions on the irreducible family of seven powers and an arbitrary eighth generator. Earlier degrees are supplied by the pure-power specialization and the same lower bounds (or the seven-power coefficient difference directly). The finite intersection is nonempty, proving the theorem.


## Exact finite checks

The optional [BigInt diagnostic](froberg-six-eight-linear-replay.js) runs with Node.js. It replays 18,304 coefficient-degree cases and 2,815 interpolation rows, including some formal input lists beyond the weight-restricted jets. These are diagnostics for the identities in §§5–6, not substitutes for the proof.
