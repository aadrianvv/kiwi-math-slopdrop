# The zero-mean criterion for digit products on primes, at all scales

Research draft. Proposed proof, pending independent review.
This is a companion to [the nonzero-limit note](PROOF.md). We use its
notation $e,g,q,K_j,P_I,D_I,W(I)$ and some of its estimates. Unlike
the nonzero-limit argument, this one has to exclude large prime sums
even on isolated scales.

## 1. Scope and reduction

Let $g$ be any unit-modulus $q$-multiplicative function in the digit
product sense. Put
$$
 A(x)=\frac1{\pi(x)}\sum_{p\le x}g(p),\qquad
 S(x,\alpha)=\frac1x\sum_{\substack{n<x\\(n,q)=1}}g(n)e(n\alpha).
$$

**Theorem.** $A(x)\to0$ if and only if
$$
 S(x,-a/r)\longrightarrow0\quad\text{for every reduced }a/r
 \text{ with }(r,q)=1\text{ and }r\text{ squarefree},                  \tag{Z}
$$
including $0/1$. Equivalently, in every case either $A(x)\to0$
or there is a rational twist as in (Z) for which, writing
$h(n)=g(n)e(-an/r)$ and $q^{L-1}\le x<q^L$,
$$
 A(x)=\frac{\mu(r)}{\varphi(r)}K_0(h)\prod_{1\le j<L} K_j(h)+o(1)
$$
with the main term bounded away from zero in modulus. Its phase need
not converge.

[Kátai, *Research problems in number theory III* (2006), §3,
Conjecture 7, p.124](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1511-15.pdf#page=4)
asks for equivalence with the test on **all** rationals. The sufficiency
direction identified there as difficult follows from (Z). The literal
necessity fails: for odd $q$ take $g(n)=e(n/4)$. The prime mean is zero
by the prime number theorem modulo 4, but $S(x,-1/4)\to\varphi(q)/q$.
The correction to the test is essential, not a change in the definition
of $q$-multiplicativity.

For fixed $a/r$, splitting into blocks of $q^b$ consecutive integers
starting at multiples of $q^b$ gives
$$
 |S(x,-a/r)|\le\frac{\varphi(q)}q
        |K_0(h)|\prod_{1\le j<b}|K_j(h)|+O(q^b/x).
$$
On full initial powers $x=q^b$ there is equality in modulus without
the error. Thus failure of (Z) implies for some permitted twist that
the product of moduli is positive in the limit. Formula (5) in §2 of
the nonzero-limit note applies and gives the displayed formula above.
There cannot be two distinct such twists modulo 1: their local factors
at digit 1 would both tend to 1 after twisting by the square-summability
argument there, whereas distinct rational phases with denominator
coprime to $q$ stay separated after multiplication by $q^j$.

Assume now (Z). We prove for $X=q^L$, $L\to\infty$, and each fixed
$w\in C_c^\infty((0,1))$ that
$$
 \frac1X\sum_{n}\Lambda(n)g(n)w(n/X)\ \longrightarrow\ 0.             \tag{A}
$$
It suffices to prove this on a further subsequence of every sequence
of lengths. This gives the result for arbitrary cutoffs by taking
$x/X\in[1/q,1]$, passing if necessary to a subsequence where this
ratio converges, and approximating the limiting interval by smooth
weights. The prime number theorem bounds the cost of the endpoint
neighborhoods. Partial summation then removes the logarithmic weight;
higher prime powers contribute negligibly.

## 2. A profile of digital oscillation

Put $d_j=1-D_{[j,j+2)}$. Pass to a weak limit $\nu$ of the measures
$$
 \frac1L\sum_{0\le j<L-1} d_j\,\delta_{j/L}
$$
on $[0,1]$. This measure is dominated by Lebesgue measure. For intervals
of digit indices $I_L$ with endpoints divided by $L$ tending to $a,b$,
we use the following alternatives.

* If $\nu([a,b])>0$ then $D_{I_L}\le X^{-c}$ for some $c>0$.
  Indeed, choose the parity carrying at least half the sum of defects
  on contained adjacent pairs and use digit factorization on disjoint
  pairs.
* If $\nu([a,b])=0$ then $W(I_L)=X^{o(1)}$. To see this, for any
  fixed block length $\ell\ge2$, if all adjacent defects in that
  block vanish, its digit string is a single linear exponential.
  In fact equality in the two-digit triangle inequality forces the
  two digit vectors to be $(e(a\theta))_{a<q}$ and
  $(e(aq\theta))_{a<q}$, the zero digits fixing the common constant.
  The shared digit at 1 makes the phases compatible. By compactness,
  for fixed $\ell$ and any $\varepsilon>0$, sufficiently small defects
  force $D\ge1-\varepsilon$ on the block. Partition $I_L$ into
  $\ell$-blocks: only $o(L)$ blocks violate this. For the good blocks
  $W\ll \log(2q^\ell)+q^{\ell/2}\sqrt{2\varepsilon}$ by §4 of the
  nonzero-limit note. Given any $\eta>0$, first choose $\ell$ large
  and then $\varepsilon$ small so this is $\le q^{\eta\ell}$;
  submultiplicativity and the trivial bound on the rest prove the claim.

In particular any isolated product over digits $[i,j)$ of the second
kind can be expanded as a $q^j$-periodic Fourier series with absolute
coefficient sum $X^{o(1)}$. Its lower $i$ digits are set to the
constant 1, adding at most $O(\log(2X))$ to the **multiplicative**
cost by the geometric sum bound. This permits removal at subpower
cost in any bilinear bound uniform under twists $e(\theta mn)$.

## 3. Nonzero profile: arbitrary locations of the active digits

Suppose $\nu\ne0$ and let $\mathcal S$ be its closed support. Use
the Vaughan decomposition in §3 of the nonzero-limit note, replacing
$1/16$ in $U=V=X^{1/16}$ by a sufficiently small fixed $u>0$.
Choose it so some interval lying strictly above $4u$ has positive
$\nu$-mass. This supplies the separate saving block for the type I
large sieve proof there: the first $\lceil\log_q(4C^2)\rceil$ digits
for $C\le X^{2u}$ remain below this block for large $L$.
The support of $w$ may change the constant in $MN\asymp X$, not
these arguments.

For type II we require a power saving in the dyadic bilinear sums of
§3b. It suffices to prove a power saving on a further subsequence of
any sequence of such boxes: if no uniform power worked, we could
take boxes with normalized sums $\ge X^{-o(1)}$. Pass to
$$
 \log_X M\to\lambda\in[u,1/2],\qquad \log_X N\to 1-\lambda,
 \qquad M\le N,\quad MN\asymp X .
$$
In each case below take $\rho=\lfloor\epsilon L\rfloor$,
$R=q^\rho$ with a sufficiently small fixed $\epsilon>0$.
We use two differencings **both in $n$**, exactly as in §3b of the
nonzero-limit note. Any added scalar twist $e(\theta mn)$ disappears
since the second difference in $n$ is zero. In particular sparse
bands can be expanded **before** applying the two differences.

For clarity, if the first shifts are $rK$, $1\le r\le R$, we can
drop digits above a cutoff $D_0$ (i.e. positions $\ge\log_q D_0$)
after the first difference whenever $MKR\ll D_0/R$ and $D_0\ll X$.
Indeed at most $O(X/R)$ product integers lie in crossing ranges,
with at most $X^{o(1)}$ repetitions. If a remaining low part below
a power $d$ is present, it cancels under any second shift divisible
by $d$. If only the band $[d,D)$ in place values remains, write
$T=D/d$, $F_j=g(dj)$ for $0\le j<T$, extended periodically, and
use $F(z)=F_{\lfloor Tz\rfloor}$ and
$$
 G(z,v_1,v_2)=F(z)\overline{F(z+v_1)F(z+v_2)}F(z+v_1+v_2).
$$
For second shifts $s'$ the expression inside the $n$-average in
(7) of that note is again
$$
 \left|\frac1M\sum_{M\le m<2M}
         G(mn/D,mrK/D,ms'/D)\right| .                                \tag{B}
$$
All chosen shifts are $o(N)$. Taking the second differences over
$1\le s'\le H$ instead of $s'=sd$, $1\le s\le R$, replaces the
second diagonal cost by $O(1/H)$ and the corresponding average by
the $H$-average.

### 3a. Support meeting the middle range

If $y\in\mathcal S\cap[\lambda,1-\lambda]$, put
$$
 J=\lfloor yL\rfloor+\rho,\quad d=q^J/R^3,\quad D=D_0=q^J R^2,
 \quad K=q^{J-\lfloor\log_q M\rfloor},\qquad s'=sd,\quad 1\le s\le R .
$$
Take $\epsilon<u/10^5$. Thus $K$ is an integer, $d\le N$,
$M\ge R^{1249}$, $d\ge R^{9997}$ and $RK,Rd=o(N)$,
including at either endpoint. The first carry condition holds.
The proof of (7)–(8) and the autocorrelation bound in §3c apply
unchanged: $T=R^5$, $MrK/D\in[r/R^2,qr/R^2]$. The interval
$[J-3\rho,J)$ has positive limiting profile mass as it straddles
$y$. This gives a power saving.

### 3b. Separated support with a low component

If the preceding case fails and there is support below $\lambda$,
let $y=\max(\mathcal S\cap[0,\lambda])$. Then $0<y<\lambda$ by
absence of atoms and the support gap. Choose $\epsilon$ so small
that $[y,\lambda+3\epsilon]$ has zero mass and
$\epsilon<\min(y,\lambda-y,u)/10^5$. Put
$$
 D=q^{\lfloor yL\rfloor},\quad d=D/R^5,\quad
 D_0=q^{\lceil\log_q M\rceil}R^2,\qquad K=1,\qquad s'=sd,\quad1\le s\le R.
$$
Expand the band of place values $[D,D_0)$ at cost $X^{o(1)}$ as
explained in §2. The first carry condition drops above $D_0$, the
second shift kills below $d$. In (B), all arguments are periodic
modulo 1 in the relevant sense: replacing $m$ by $m+D$ does not
change the integrand. Replace the average by one full period
$D\le m<2D$ at a cost $O(D/M)$, a power saving.

Apply the calculation of §3c there with $M$ in the discrepancy step
replaced by $D$ and $A=r$: here $N\ge d$, $d\ge R^{9997}$, and
$D\ge R^{1249}$. The bin count $O(R^{20})$ becomes $O(R^{21})$
since $A\le R$; the stated error remains $O(R^{-5})$.
Now $AT\ge T$ so take the entire block length $B=T=R^5$ in the
autocorrelation estimate. This block immediately below $y$ has
positive mass (no support just above $y$ and no atom at $y$).
The same average over $(s,T)$ proves a power saving.

### 3c. Support only above the middle

It remains that $y=\min\mathcal S>1-\lambda$. Then $y<1$.
Choose $\epsilon<\min(1-y,u)/10^5$, and put
$$
 d=q^{\lfloor yL\rfloor},\quad J=\lfloor yL\rfloor+3\rho,
 \quad D=D_0=dR^5,\qquad K=q^{J-\lfloor\log_q M\rfloor},
 \qquad H=K R^{20}.
$$
Expand the entire product below $d$ at cost $X^{o(1)}$. The first
carry condition holds and now we can take arbitrary second shifts
$1\le s'\le H$ since nothing remains below $d$. We have $H=o(N)$.
Discard $s'<H/R$ at a cost $O(1/R)$, and write
$$
 A=MrK/D\in[r/R^2,qr/R^2],\qquad C=Ms'/D\in[R^{17},qR^{18}].
$$

Outside $O(NR^{-60})$ values of $n$, we have
$\|hn/D\|\ge R^{100}/M$ for $1\le h\le R^{30}$.
Indeed for each $h$ there are
$O((1+hN/D)(1+R^{100}D/(hM)))$ exceptions by interval counting.
Sum this and use $M,N,D,X/D\ge R^{1000}$.
For other $n$ the average before absolute values in (B) equals
$$
 \int_1^2\int_0^1 G(z,At,Ct)\,dz\,dt+O_q(R^{-5}).
$$
In detail, split $m/M$ into $R^{40}$ bins. The discrepancy in count
for $z$ in a bin with $Y'$ terms is
$O(Y'R^{-30}+MR^{-100}\log R)$ by Erdős–Turán. There are $O(T)$
cuts when the other two arguments are frozen; moving them inside
a bin affects intervals of total length $O_q(T R^{-22})$. The same
freezing and unfreezing as in §3c of the nonzero-limit note therefore
costs $\ll_q T(R^{-22}+R^{-30}+R^{-60}\log R)+R^{40}/M$.

In this integral replace $Ct$ by an independent uniform variable
modulo 1 at a cost $O((1+TA)/C)$: partition into periods of length
$1/C$ and freeze $At$, since after integration in $z$ the change
from moving the second argument by $\Delta$ is $O(T|\Delta|)$.
A uniform third argument corresponds, for the correlation, to an
independent uniform translate of $z$. Namely the integral at fixed
second argument $v$ becomes
$|\int_0^1 F(z)\overline{F(z+v)}\,dz|^2$.
For $v=(j+\xi)/T$, $0\le\xi<1$, this is at most
$(1-\xi)C_1(j)+\xi C_1(j+1)$ by convexity, with $C_1$ as in §3c
of the nonzero-limit note. Since $AT\ge R^3$, that autocorrelation
bound applies with length $B=R^3$ and the saving block
$[J-3\rho,J)$. It has positive mass immediately to the right of
$y$. This finishes all nonzero-profile cases.

## 4. Zero profile: trim both ends

Assume $\nu=0$. The issue here is that $o(L)$ consecutive digits at
either end could still be highly irregular, and $L$ is prescribed.
Fix $\eta=1/1000$. We can remove $b,c=o(L)$ low and high digits,
both $b,c\to\infty$, so for every prefix and suffix $I$ of the
middle block $I_*=[b,L-c)$,
$$
 W(I)\ll_q q^{\eta |I|}.                                             \tag{C}
$$
Indeed use the fixed aligned $\ell$-blocks in §2, with good bound
$q^{\eta\ell/2}$ and $o(L)$ bad blocks. Discard first at least
$\sqrt L$ digits at both ends rounding up to block boundaries.
Among the remaining blocks write $B(k)$ for the number of bad
ones in the first $k$. Remove a prefix ending at a maximum of
$B(k)-\eta k$ (including $k=0$); this removes only $o(L)$ blocks
and leaves every prefix with bad fraction $\le\eta$. Do the same
from the other end, which does not affect that property. This
proves (C) including partial blocks. We also have $W(I_*)=X^{o(1)}$
by §2.

Put $Q=q^b$, $P=q^c$, $B=X/(QP)$, so $P,Q=X^{o(1)}$. For
$0\le n<X$, write the low product as $f(n\bmod Q)=g(n\bmod Q)$,
and the high product as a step function of $n/X$, constant on
each interval of length $1/P$ with endpoints in $P^{-1}\mathbb Z$.
Smooth this last function on the circle by convolution with a
smooth nonnegative bump of integral one supported on
$[-1/(P\log^4 X),1/(P\log^4 X)]$. The normalized cost in (A)
is $O((\log X)(1/\log^4 X+P/X))$ by counting integers near
boundaries **before** Fourier expansion. Multiply by $w$ and
denote the resulting smooth weight by $U$. It has fixed compact
support inside $(0,1)$,
$$
 \|U\|_\infty\ll_w1,\quad \int|U'|\ll_w P,\quad
 \|U^{(j)}\|_\infty\ll_{w,j}(P\log^4 X)^j .
$$
Expansion of the middle product in its $B$-grid gives (A), up to
$o(1)$, as
$$
 \sum_{k=0}^{B-1} P_{I_*}(k/B) V_k,\qquad
 V_k=\frac1X\sum_n\Lambda(n)f_k(n\bmod Q)U(n/X)e(kn/(BQ)),           \tag{D}
$$
where $f_k(u)=f(u)e(-ku/(BQ))$ for $0\le u<Q$.
This follows by expanding at the integer $\lfloor n/Q\rfloor$;
in particular the last factor in $f_k$ is needed.

Choose
$$
 Y=(PQ(1+W(I_*))\log X)^{100}=X^{o(1)}.
$$
Call $k$ major if $k/B=a/r+t/B$ with a reduced fraction $a/r$,
$r\le Y$, $|t|\le Y$. Use lifts to the real line, so an arc
crossing 0 is included. The rational center is unique for large
$X$ by separation. For other $k$ expand $f_k$ at cost $\le\sqrt Q$.
No frequency $(k/B+j)/Q$ lies within $Y/X$ of a rational of
denominator $\le Y$; multiplying by $Q$ would make $k$ major.
Dirichlet approximation with bound $\lceil2X/Y\rceil$ and the
Vinogradov–Vaughan estimate used in §5 of the nonzero-limit note,
uniform on initial sums up to $X$, give
$$
 |V_k|\ll_w P\sqrt Q(\log X)^4Y^{-1/2}
$$
by partial summation. The total non-major contribution is $o(1)$
even after multiplying by $W(I_*)$.

For any $1\le R\le Y$, (C) and the proof of (12) there with length
$B$ give
$$
 \sum_{k:\ r\le2R,\ |t|\le2R} |P_{I_*}(k/B)|
       \ll_q R^{3\eta}\log(2R),                                      \tag{E}
$$
where the sum only includes major $k$. We now prove
$$
 |V_k|\ll_{q,w}
       r^{-2/5}(1+|t|)^{-1/2}+O_w(Y^{-2}),                  \tag{F}
$$
and $V_k=o(1)$ whenever $r,|t|$ stay bounded, under (Z).
Indeed these imply the result by (E), summing dyadic shells of
$\max(r,|t|)$ and then treating the bounded core, which contains
only boundedly many $k$.

## 5. Major arcs with arbitrary end digits

Fix a major $k$. The arithmetic weight in (D) is the product of
$e(tPn/X)$ and the periodic function $f_k(n\bmod Q)e(an/(Qr))$.
Put $m=Qr$. On units modulo $m$ expand this latter function in
Dirichlet characters, writing $c_\chi$ for its coefficients.
Uniformly,
$$
 |c_\chi|\le \sqrt{\frac{m}{\varphi(m)}}\sqrt{\tau(r)/r}
                 \ll_q r^{-2/5}.             \tag{G}
$$
For the estimate condition on $u=n\bmod Q$ and use Cauchy.
The mean over all $u\bmod Q$ of
$$
 \left|r^{-1}\sum_{v\bmod r}
       \overline{\chi(u+Qv)}e(av/r)\right|^2
$$
equals
$$
 \frac1r\sum_{h\bmod r} e(ah/r)
       \frac1m\sum_{n\bmod m}\overline{\chi(n+Qh)}\chi(n).
$$
The inner correlation has modulus $\le\varphi(m)/m$ and is invariant
under multiplying $h$ by a unit modulo $r$: lift that unit to one
modulo $m$ and change variables. Grouping by $(h,r)$ thus leaves
Ramanujan sums of absolute value at most one, since $(a,r)=1$.
This proves the first inequality of (G) after multiplying the
Cauchy bound by $m/\varphi(m)$. For the second use
$m/\varphi(m)\le(q/\varphi(q))r/\varphi(r)$ and the standard
subpower bounds for $r/\varphi(r)$ and $\tau(r)$.

The principal coefficient vanishes if $(q,r)>1$: in the lift sum
over $v$ the coprimality requirement when $(u,Q)=1$ does not
depend on $v$ at primes dividing $Q$, so the primitive additive
character cancels on the corresponding part of $r$. When $(r,q)=1$,
averaging the lifts on the units modulo $r$ gives
$$
 c_{\chi_0}=\frac{\mu(r)}{\varphi(r)}
    \frac1{\varphi(Q)}\sum_{\substack{0\le u<Q\\(u,Q)=1}}
       g(u)e(-a\overline Q u/r)e(-tu/(BQ)),                          \tag{H}
$$
where $\overline Q$ is the inverse modulo $r$ with the evident
convention at 1. Indeed $u+Qv$ runs through the units modulo
$r$ on the admissible lifts. When $r,|t|$ are bounded the last
factor tends uniformly to 1, and the finitely many possible
reduced phases in (H) are covered by (Z) if $\mu(r)\ne0$.
Thus the principal coefficient tends to zero on this bounded core.

### The analytic estimate

For $\chi\bmod m$ let $\chi^*$ denote its primitive inducing character.
These are distinct as $\chi$ varies with fixed $m$.
Prime powers supported at primes dividing $m$ (in omitting nonunits
or replacing $\chi$ by $\chi^*$) cost $O_w((1+m)\log^2 X/X)$
in total, since $|c_\chi|\le1$. Set
$$
 J_t(z)=\int_0^\infty U(v)e(tPv)v^{z-1}\,dv .
$$
In $-1/2\le\Re z\le2$ we have for each fixed integer $j\ge1$
$$
 |J_t(z)|\ll_{w,j}\min\left(1,
       \left(\frac{Y^2}{1+|\Im z|}\right)^j\right),\qquad
 |J_t(z)|\ll_w(1+|t|)^{-1/2}.                                      \tag{I}
$$
The first follows by integrating by parts in $\log v$.
For the second assume $|t|\ge4$. The phase derivative
$2\pi tP+(\Im z)/v$ is monotone. On the fixed support interval
where its modulus is $<P\sqrt{|t|}$ we have
$|\Im z|\asymp_w P|t|$, so this interval has length
$O_w(|t|^{-1/2})$. On the remainder the first derivative estimate
with amplitude of total variation $O_w(P)$ gives the same bound.
This avoids a loss for the number of high digit intervals.

With $Z=Y^{10}$, the smooth explicit formula gives
$$
 \frac1X\sum_n\Lambda(n)\chi^*(n)U(n/X)e(tPn/X)
  =1_{\chi=\chi_0}J_t(1)
     -\sum_{\substack{\rho'=\beta+i\gamma\\|\gamma|\le Z}}
          X^{\rho'-1}J_t(\rho')+O_w(Y^{-5}),                        \tag{J}
$$
summing nontrivial zeros with multiplicity. To recall the details,
apply Mellin inversion on $\Re z=2$ to
$-(L'/L)(z,\chi^*)X^{z-1}J_t(z)$ and shift to $-1/2$.
The pole at 1 is present only for the zeta function, and the
possible trivial zero at 0 costs $O_w(X^{-1})$.
The functional equation bounds the logarithmic derivative on
the left line by $O(\log(m(2+|\Im z|)))$; thus that line costs
$O_w(X^{-3/2}Y^2\log(2mY))$ by (I). Horizontal segments vanish
along heights avoiding zeros, by the standard local partial-fraction
expansion of $L'/L$ and rapid decay in (I). Concretely one may
choose heights in each successive unit interval at distance
$\gg1/\log(m(2+|\Im z|))$ from zero ordinates, using the classical
$O(\log(m(2+|\Im z|)))$ local zero count. The same count and (I)
with $j=4$ make the omitted zero tail $O_w(Y^{-5})$.
Here $m\le Y^2$ and $Y=X^{o(1)}$.

We spell out the zero-density and exceptional-zero inputs. Gallagher's
log-free estimate in
[Thorner–Zaman, (1.1)–(1.3)](https://arxiv.org/pdf/2208.11123#page=1)
bounds the total number with $\beta>\sigma$, $|\gamma|\le Z$
over primitive Dirichlet characters of conductor $\le Z$ by
$\ll Z^{C(1-\sigma)}$, for $0\le\sigma<1$ with absolute $C$.
Consequently
$$
 \sum_{\chi\bmod m}\ \sum_{|\gamma|\le Z} X^{\beta-1}\ll1.            \tag{K}
$$
Indeed split $(1-\beta)\log X$ into successive unit intervals;
the $j$th contributes $\ll e^{-j}Z^{C(j+1)/\log X}$, summable
uniformly as $\log Z=o(\log X)$. Use the bound at $\sigma=0$
for the last interval if needed.

For fixed $r$ the left side of (K) is $o(1)$. The usual Dirichlet
zero-free region gives $1-\beta\gg1/\log(3Z)$ for these conductors
and heights, except possibly a real zero of a real primitive
character. But all conductors here divide $q^b r$; its set of
prime divisors is fixed. Only finitely many primitive real characters
occur, since their odd local conductors divide the respective
primes and their 2-part divides 8. Their real zeros stay a fixed
positive distance from 1 by nonvanishing at 1. The zeta function
has the usual zero-free region as well. Thus
$(1-\beta)\log X\to\infty$ uniformly for fixed $r$, and the same
summable bound proves the assertion. **No exclusion of exceptional
zeros is used for growing $r$**; (K) counts them too.

Multiplying (J) by $c_\chi$ and summing, (G), (I) and (K) give
the stated major-arc bound (F).
For bounded $r,|t|$, (H) and the strengthened (K) give $o(1)$.
This proves (A) in the zero-profile case and completes the theorem.
