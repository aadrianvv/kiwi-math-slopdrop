# Hall’s first nonpositive Taylor coefficient: the sharp uniform bound

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

R. Hall, in [Hayman–Lingham, *Research Problems in Function Theory*, Problem 7.34](https://arxiv.org/pdf/1809.07200#page=171), asks for a sharp or good upper bound in terms of the exponents, with a view to Turán's power-sum method. We give the exact best bound in terms of the number of factors and total exponent, as well as refinements when the exponents or conjugacy pattern are specified.

## 1. Statement

Take $n\ge1$, $\beta_j>0$, $\zeta_j\in\mathbb C$, and use the germs equal to one at the origin. Suppose
$$
 F(z)=\prod_{j=1}^n(1-\zeta_j z)^{\beta_j}
 =1+\sum_{k\ge1}a_k z^k,\qquad a_k\in\mathbb R.
$$
Put $B=\sum_j\beta_j$, $M=\lceil B\rceil$ and $I(F)=\min\{k\ge1:a_k\le0\}$, with value infinity if necessary.

**Theorem.** For each $n\ge1$ and real $B>0$,
$$
 \boxed{\displaystyle
 \max_{F:\ n,\ \sum\beta_j=B}I(F)=
 U(n,B):=
 \begin{cases}
 (M+1)3^{(n-1)/2}, & n\ \text{odd},\\[2mm]
 (M+2)3^{(n-2)/2}, & n\ \text{even}.
 \end{cases}} \tag{1}
$$
Thus the exponential dependence on the number of factors cannot be removed even for arbitrarily small fixed total exponent. The maximum in (1) varies the exponents subject to their sum. This is not proposed as the optimum for each individual vector: for instance for integer exponents the sharp bound is $B+1$, by degree and $(1+z)^B$.

**Power-sum consequence.** For $q\ge1$, $w_j>0$ and arbitrary $u_j\in\mathbb C$, some $1\le k\le 3^q$ has
$$
 \Re\sum_{j=1}^q w_j u_j^k\ge0.
$$
The index $3^q$ is best possible with arbitrary positive weights and radii. A [separate appendix](STRICT.md) treats strict positivity for nontrivial bases.

## 2. A polynomial certificate

Write $\Theta=z\,d/dz$. For a factor $G$ of exponent mass $b$, seek a nonzero polynomial $q$ of degree $d$ with nonnegative coefficients, positive constant term, and such that
$$
 A_G=(d+b)q-\Theta q-q\,\frac{\Theta G}{G} \tag{2}
$$
is a polynomial with nonnegative coefficients. Certificates multiply: for $G=\prod G_i$, take $q=\prod q_i$; (2) is then $\sum_i A_{G_i}\prod_{j\ne i}q_j$, with degrees and masses added.

If $G$ has real coefficients and constant term one, and $d+b>0$, such a certificate implies
$$
 I(G)\le d+\lceil b\rceil. \tag{3}
$$
Indeed $A_G G=(d+b-\Theta)(qG)$. At order $k=d+\lceil b\rceil$, if all positive-index coefficients of $G$ through that order were positive, the left side would be strictly positive by $A_G(0)>0$ and the right side nonpositive.

For $(1+r z)^b$ with $r>0$ take $q=1+rz$: (2) is $1+b$. A factor $(1-rz)^b$ can simply be discarded when seeking an upper bound, as its inverse has positive coefficients. More generally, if a factor's inverse has nonnegative coefficients through order $K$ and constant term one, dividing by that factor preserves strict positivity of a run through $K$.

## 3. A conjugate pair costs at most twice its inverse threshold in degree

Consider
$$
 Q(z)=1-2cz+z^2,\qquad c=\cos\theta,\quad 0<\theta<\pi,\quad G=Q^b,\quad b>0 .
$$
The exponent mass of $G$ is $2b$. Write $u_j=[z^j]Q^{-b}$ and $m=\min\{j\ge1:u_j\le0\}$, allowing $m=\infty$.

**Lemma.** If $m<\infty$, $G$ has a certificate of degree $d\le2m$. The same holds with $z$ replaced by $rz$ for any $r>0$.

For $c\le0$, $m=1$, and $q=Q$ gives $(2+2b)Q-(1+b)\Theta Q=(1+b)(2-2cz)$, as required. Assume $0<c<1$, so $m\ge2$. We have
$$
 m\ge\left\lceil\frac{\pi}{2\theta}\right\rceil, \tag{4}
$$
since for $j\theta<\pi/2$ the coefficient $u_j$ is a sum of positive multiples of $\cos((2l-j)\theta)$ for $0\le l\le j$, by the binomial expansion of the two inverse factors.

First let $v_j=[z^j]Q^{-b-1}$, with negative subscripts zero. Then
$$
 u_j=v_j-2cv_{j-1}+v_{j-2},\qquad
 j u_j=2b(c v_{j-1}-v_{j-2}). \tag{5}
$$
The second identity is differentiation. Keep these $v_j$ through $j=m-1$. They are positive: for $1\le j<m$, (5) implies $c v_{j-1}>v_{j-2}$ and $v_j>c v_{j-1}$. At the switch we have $c v_{m-1}\le v_{m-2}$ by (5) at $m$.

From $j=m$ onward instead use the recurrence
$$
 v_j=2c v_{j-1}-v_{j-2}
$$
until the first nonpositive term. At each such step $c v_{j-1}\le v_{j-2}$: the new value is at most $c v_{j-1}$ so the inequality propagates while terms stay positive. The first nonpositive term occurs at $m-1+l$ for some $1\le l\le\lceil\pi/(2\theta)\rceil$. Indeed the continued sine recurrence gives
$$
 v_{m-1+l}=v_{m-1}\cos(l\theta)
  +\frac{c v_{m-1}-v_{m-2}}{\sin\theta}\sin(l\theta),
$$
nonpositive at the indicated upper endpoint.

Truncate just before that term: $D=m-2+l$, $V=\sum_{j=0}^D v_jz^j$, now setting $v_j=0$ for $j>D$. Then $QV$ has nonnegative coefficients. They equal $u_j$ for $j<m$, vanish for $m\le j\le D$, are the negative of the discarded term at $D+1$, and equal $v_D$ at $D+2$. Furthermore
$$
 [z^j]\big(\Theta(QV)+b(\Theta Q)V\big)
 = j[z^j]\,(QV)-2b(c v_{j-1}-v_{j-2})\ge0. \tag{6}
$$
There is equality for $j<m$ by (5). From $m$ through $D+1$ use the propagated inequality, and for $D+2$ the last parenthesis is $-v_D$.

Reverse $QV$ to get $q(z)=z^{D+2}Q(1/z)V(1/z)=Q(z)z^D V(1/z)$. This has positive constant term and degree $d=D+2=m+l\le 2m$ by (4). Reversing (2) at degree $d$, using exponent mass $2b$ and $z^2 Q(1/z)=Q(z)$, gives exactly $\Theta(QV)+b(\Theta Q)V$. Thus (6) proves the certificate. Positive dilation preserves every coefficient sign and commutes with $\Theta$. This proves the lemma.

## 4. Upper bound and exponent-sensitive refinements

Pool repeated nonzero $\zeta_j$ by adding exponents and drop zero $\zeta_j$. The rational logarithmic derivative $F'/F$ has real Taylor coefficients, hence is invariant under conjugation. Its poles $1/\zeta_j$ have residues equal to the pooled exponents, so the nonreal factors form conjugate pairs of equal pooled exponent. Discard positive real $\zeta_j$ as explained in §2. We are left with $s$ negative real factors and $p$ conjugate pairs, $s+2p\le n$.

Suppose $s\ge1$. Start with the certificates for all negative real factors, total degree $d=s$. While some unprocessed pair has finite inverse threshold $m\le d+M$, include it and its certificate, increasing $d$ by at most $2m$. When this stops, every excluded pair has inverse coefficients positive through $d+M$. If the original run were strictly positive through that order, so would be the run after division by all discarded and excluded factors. But the included product has exponent mass at most $B$ and certificate degree $d$, contradicting (3). Each step at most triples $d+M$, so
$$
 I(F)\le (M+s)3^p\qquad(s\ge1). \tag{7}
$$

If $s=0$ and $I(F)>1$, at least one pair must have $m=1$: otherwise dividing by all the factors would give a strictly positive linear coefficient for the constant one. Include that pair first with degree two and process the rest as before. This gives
$$
 I(F)\le (M+2)3^{p-1}\qquad(s=0,\ p\ge1). \tag{8}
$$
If nothing remains then $I(F)=1$. For $s\ge3$ replacing $(s,p)$ by $(s-2,p+1)$ can only increase the bound (7), since $3(M+s-2)\ge M+s$. The terminal values for $s=1,2$ and the bound (8) agree with (1) at $s+2p$. As $U(n,B)$ increases with $n$, this proves the upper bound.

In particular one can sharpen the uniform bound for prescribed exponents by taking (7)–(8) only over conjugacy patterns permitted by equal sums over disjoint index groups. For example, if no two disjoint nonempty sublists have equal total, the bound is $M+n$ rather than exponential.

## 5. Sharpness

We use an extension step that preserves total exponent. Suppose a product $H$ has real coefficients strictly positive in degrees $1,\ldots,K-1$, $K\ge1$. For a small $b>0$ lower its exponents proportionally so their sum becomes $B-2b$, where $B$ is the original mass. Denote the new product by $H_b=H^{1-2b/B}$; it still has real coefficients converging coefficientwise to those of $H$.

Choose $\theta$ strictly between $\pi/(2K)$ and $3\pi/(2(3K-1))$. Then $\cos(k\theta)<0$ for every $K\le k\le 3K-1$. Adjoin a pair
$$
 G_R(z)=(1-2R\cos\theta\, z+R^2 z^2)^b,\qquad b=R^{-K+1/2}.
$$
For each fixed $k\ge1$,
$$
 [z^k]G_R=R^k\left(-\frac{2b}{k}\cos(k\theta)+O_k(b^2)\right),
$$
by differentiating in $b$ at zero. This tends to zero for $k<K$. For $K\le k\le3K-1$, its positive leading term tends to infinity and dominates every lower-degree coefficient of $G_R$. Hence for sufficiently large $R$, $H_bG_R$ has a strictly positive run through $3K-1$. It has two more factors and the same total exponent $B$.

For odd $n$, the one-factor seed $(1+z)^B$ has positive coefficients through $M$. For even $n$ we construct a two-factor seed positive through $M+1$:

* If $0<B\le1$, take $(1+z+z^2)^{B/2}$; the coefficients in degrees one and two are positive.
* For $B>1$ nonintegral, take $(1+z)^{B-1}(1+r z)$ with
  $$
   \frac{M-B}{M}<r<\frac{M+1-B}{M+1}.
  $$
  The interval is nonempty. The coefficients $c_k=\binom{B-1}{k}$ are positive through $M-1$, with $c_M/c_{M-1}=-(M-B)/M$ and $c_{M+1}/c_M=-(M+1-B)/(M+1)$. Thus both $c_M+r c_{M-1}$ and $c_{M+1}+r c_M$ are positive.
* For integer $B=M\ge2$, take $(1+z)^{M-1-\epsilon}(1+(2\epsilon/M)z)^{1+\epsilon}$ with sufficiently small $\epsilon>0$. Degrees through $M-1$ remain positive by continuity. In degree $M$ the first factor alone contributes $-\epsilon/M+O_M(\epsilon^2)$ and the cross term with the linear coefficient of the second contributes $2\epsilon/M+O_M(\epsilon^2)$. In degree $M+1$ the first factor alone contributes $\epsilon/(M(M+1))+O_M(\epsilon^2)$ and all other contributions are $O_M(\epsilon^2)$. Hence these coefficients too are positive.

Apply the extension step $(n-1)/2$ or $(n-2)/2$ times respectively. This attains the upper bound and proves (1).

## 6. Weighted power sums

For the asserted universal index take
$$
 F(z)=\prod_{j=1}^q\big((1-u_jz)(1-\bar u_jz)\big)^{\delta w_j}
 =\exp\!\left(-2\delta\sum_{k\ge1}\frac{z^k}{k}
                         \Re\sum_jw_j u_j^k\right)
$$
with $0<2\delta\sum_jw_j\le1$. If all the real sums were negative through $3^q$, the coefficients of $F$ would be strictly positive through that index, contrary to (1) with $n=2q$ and $M=1$.

For sharpness begin with the empty sum and $K=1$. Whenever the sums are strictly negative through $K-1$, add one term of weight $R^{-K+1/2}$ and base $R e^{i\theta}$ with the angle of §5. For large $R$ this changes the first $K-1$ sums negligibly and dominates negatively for every index from $K$ through $3K-1$. Iterating gives strict negativity through $3^q-1$. A common positive rescaling of all bases preserves the sign at each index.
