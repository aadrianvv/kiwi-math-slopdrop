# The diameter of sumset races grows like $H^{2+o(1)}$

*AI-generated research draft. It has not been peer reviewed.*

## Source question

Fox, Kravitz and Zhang, *Finer control on relative sizes of iterated sumsets*,
[arXiv:2506.05691](https://arxiv.org/abs/2506.05691) (EJC 33(1) (2026) #P1.56),
§1.3 and §4. For finite $A\subseteq\mathbb Z$ let $hA=\{a_1+\dots+a_h:a_i\in A\}$. Let
$\nu(H)$ be the least $N$ such that for every choice of signs
$\epsilon_1,\dots,\epsilon_H\in\{-,+\}$ there are $A,B\subseteq[0,N]$ with
$\operatorname{sgn}(|hA|-|hB|)=\epsilon_h$ for every $1\le h\le H$. Their Theorem 1.7
gives $H+1\le\nu(H)\ll H^3$. In §4 they ask for the asymptotic growth of $\nu(H)$
and say the upper bound "seems particularly ripe for improvement".

(Throughout, $[a,b]$ means $[a,b]\cap\mathbb Z$.)

## Verdict

**The exponent is settled: it is 2. The exact order is still open, up to a factor
$\log H$.**

**Theorem.** There are absolute constants $c>0$ and $H_0$ such that for all $H\ge H_0$
$$
\frac{cH^2}{\log H}\ \le\ \nu(H)\ \le\ 24(H+1)^2 .
$$
The upper bound holds for every $H\ge1$. In particular $\log\nu(H)/\log H\to2$.

**Not claimed.**
* The order of $\nu(H)$ up to constants. The factor $\log H$ between the two bounds
  is still open.
* The constants $c$ and $H_0$ are not optimized and are not computed. They are
  explicit in principle, but very poor: $c$ is about $10^{-6}$.
* The internal draft `partials/r120-sumset-races/PROOF.md` proposes
  $\nu(H)\ll H^2/\sqrt{\log H}$. I have **not** verified it, and nothing here
  depends on it (see §5).

**Credit.** Neither half is new to this file. Both arguments come from earlier
unreviewed internal drafts in this repository. The lower-bound argument is that of
`partials/r120-sumset-races/quadratic/near-quadratic.md`. The upper-bound
construction is that of
`partials/audit-b8-sumset-race-diameter-bounds/supporting/QUADRATIC-DIAMETER-SUMSET-RACES.md`,
which modifies the Fox–Kravitz–Zhang $\kappa(H)$ gadgets. This file contributes the
following:
* a line-by-line check of both arguments;
* a self-contained rewrite with every step and an explicit constant at each step;
* corrections of small slips (listed in §6);
* exact finite checks (§4).

Together with the upper bound, the lower-bound draft makes obsolete the drafts
claiming $\nu(H)\gg H^{3/2}$ (Audit B8) and $\nu(H)\gg H^{9/5}$
(`partials/r120-sumset-races/race-diameter.md`).

**Literature.** I searched arXiv and the web in December 2026 for "iterated sumsets",
"sumset races", "Fox Kravitz Zhang" and "ν(H)". I found no published bound on
$\nu(H)$ beyond FKZ Theorem 1.7. Related papers that study other parameters:
arXiv:2412.18598, 2505.11233, 2601.11490, 2609.01690 and 2610.02216.
2610.02216 studies $\nu(h,4)$ for four-element sets, which is a different quantity.

---

## 1. Reduction of the lower bound to a counting statement

Let $I=[\lceil H/2\rceil,H]$, so $|I|\ge H/2$. Let $S(N,H)$ be the number of distinct
vectors $(|hA|)_{h\in I}$ as $A$ ranges over subsets of $[0,N]$.

**Proposition 1.** There are absolute constants $C_1$ and $H_1$ such that for
$H\ge H_1$ and $1\le N\le H^2$,
$$
\log_2 S(N,H)\le C_1\Big(\frac NH+1\Big)\log_2 H .
$$

*Proof of the lower bound from Proposition 1.* Put $N=\lfloor cH^2/\log_2H\rfloor$
with $c=1/(8C_1)$, and suppose that $\nu(H)\le N$. Then every sign vector in
$\{\pm\}^I$, extended arbitrarily to $[1,H]$, is realized by sets $A,B\subseteq[0,N]$.
The signs on $I$ are determined by the two vectors $(|hA|)_{h\in I}$ and
$(|hB|)_{h\in I}$. Hence
$$
2^{H/2}\le 2^{|I|}\le S(N,H)^2\le 2^{2C_1(cH+\log_2H)}=2^{H/4+2C_1\log_2H},
$$
which is false for large $H$. So $\nu(H)>N$. $\square$

## 2. Proof of Proposition 1

Write $\lambda_A(h)=|hA\cap[0,X)|$, where $X$ is defined below. All statements are
for $H\ge H_1$, with $H_1$ large enough for the finitely many explicit inequalities
marked "($H$ large)". Fix $N\in[1,H^2]$, and put
$$
L=\lceil 1024N/H\rceil,\qquad R=\lceil 2N/L\rceil\le H/512+1,\qquad
T=\lfloor H/16\rfloor,\qquad \tau=\lfloor T/2\rfloor .
$$

**Small sets.** The empty set gives one vector. If $1\le|A|\le L$, the vector is
determined by $A$ itself. This gives at most $(N+2)^L$ vectors, and
$L\log_2(N+2)\le(1024N/H+1)\cdot 3\log_2H$.

**Normalization.** Let $|A|\ge L+1\ge2$. Replacing $A$ by $(A-\min A)/g$, with $g$
the gcd of the differences, changes no $|hA|$. So assume $\min A=0$,
$D=\max A\in[1,N]$ and $\gcd(A)=1$.

**Lemma K (Kneser).** Let $G$ be a finite abelian group, let $U\subseteq G$ with
$0\in U$ generate $G$, and let $k\ge1$. If $kU\ne G$, then $|kU|\ge k|U|/2$. In
particular, $k|U|\ge2|G|$ implies $kU=G$.

*Proof.* Let $J$ be the stabilizer of $kU$. Kneser's theorem gives
$|kU|\ge k|U+J|-(k-1)|J|$. Since $kU\ne G$ and $kU+J=kU$, we have $J\ne G$.
Because $U$ generates $G$, we have $U\not\subseteq J$, so $U+J$ contains at least two
cosets of $J$ and $|J|\le|U+J|/2$. Hence
$|kU|\ge k|U+J|-k|U+J|/2\ge k|U|/2$. $\square$

**Step 1 (central interval).** Let $U$ be the image of $A$ in $\mathbb Z/D\mathbb Z$.
It contains $0$, it generates (since $\gcd(A)=1$), and $|U|=|A|-1\ge L$. So
$R|U|\ge 2N\ge2D$, and Lemma K gives $RU=\mathbb Z/D\mathbb Z$. Let $h\ge 2R$ and
$x\in[RD,(h-R)D]$. Pick $y\in RA$ (a sum of exactly $R$ elements, zeros allowed)
with $y\equiv x\pmod D$. Then $y\in[0,RD]$ and $t=(x-y)/D\in[0,h-R]$, so
$x=y+tD+0+\dots+0\in hA$. Every $h\in I$ satisfies $h\ge H/2\ge 2R$ ($H$ large). So,
with $X=RD$ and $hA\subseteq[0,hD]$,
$$
|hA|=\lambda_A(h)+\big((h-2R)D+1\big)+\lambda_{D-A}(h)\qquad(h\in I).
$$
The last term holds because $hA\cap((h-R)D,hD]=hD-\big(h(D-A)\cap[0,X)\big)$.
The set $D-A$ is normalized with the same $D$. The parameter $R$ depends only on
$N$ and $H$. It therefore suffices to show:

> **(★)** For a normalized $A$ with $|A|\ge L+1$ and given $D$, the restriction
> $\lambda_A|_I$ takes at most $H^3+(N+2)^{1+32000N/H}$ values.

Then $S(N,H)\le 1+(N+2)^L+(N+1)\big(H^3+(N+2)^{1+32000N/H}\big)^2$, which gives
Proposition 1.

**Step 2 (canonical words).** Let $A^*=A\setminus\{0\}$, ordered decreasingly. A
*word* is a vector $n\in\mathbb Z_{\ge0}^{A^*}$. Its length is $|n|=\sum n_a$ and its
value is $\sigma(n)=\sum n_aa$. Let $\ell(x)$ be the least length of a word of value
$x$ (with $\ell(0)=0$, and $\ell(x)=\infty$ if there is none). Since $0\in A$, we have
$x\in hA$ if and only if $\ell(x)\le h$. If $\ell(x)<\infty$, the canonical word $c(x)$
is the lexicographically largest word of value $x$ and length $\ell(x)$.

*Lemma W1.* If $n=c(x)$ and $0\le n'\le n$ coordinatewise, then
$n'=c(\sigma(n'))$.

*Proof.* Put $y=\sigma(n')$ and $p=c(y)$. If $|p|<|n'|$, then $n-n'+p$ has value
$x$ and length less than $\ell(x)$. So $|p|=|n'|$, and $p\ge_{\rm lex}n'$. If
$p\ne n'$, then $n-n'+p>_{\rm lex}n$ (lex order is translation invariant), with the
same value and length. This contradicts the choice of $n$. $\square$

*Lemma W2.* If $n=c(x)$, then $\prod_a(n_a+1)\le x+1$. Indeed, distinct
$n'\le n$ are distinct canonical words by W1. They therefore have distinct values,
all lying in $[0,x]$.

**Step 3 (long words).** We have $X=RD\le(H/512+1)H^2<H^3$. Let
$\Lambda=\{x\in[0,X):H/4\le\ell(x)\le H\}$.

*Lemma W3.* If $x<H^3$ and $\ell(x)\ge H/4$, then some coordinate of $c(x)$ is at least
$T$ ($H$ large).

*Proof.* By W2, $c(x)$ has at most $3\log_2H$ nonzero coordinates, and at most three
coordinates $\ge H^{4/5}$, since four would give a product $>H^{16/5}$. The
coordinates below $H^{4/5}$ sum to less than $3H^{4/5}\log_2H$. So the largest
coordinate exceeds $(H/4-3H^{4/5}\log_2H)/3\ge H/16$. $\square$

If $\Lambda=\emptyset$, then for $h\in I$ we get
$\lambda_A(h)=\#\{x<X:\ell(x)<H/4\}$, a constant with at most $H^3$ possible values.
This accounts for the first term in (★). Otherwise let $m$ be the largest
$a\in A^*$ such that $c(x)_a\ge T$ for some $x\in\Lambda$.

*Lemma W4.* (i) $Tm<X$. (ii) $\ell(jm)=j$ and $c(jm)=je_m$ for $1\le j\le T$.
(iii) $w:=|A\bmod m|\le100D/T$.

*Proof.* (i) and (ii) follow from W1 applied to $Te_m\le c(x)$, which has value at
most $x<X$.

(iii) Suppose $w>100D/T$. Since $w\le m\le D$, we have $D<Tm/100$. Put
$k=\lceil2m/w\rceil\le3m/w<3Tm/(100D)\le3T/100$. The image of $A$ modulo $m$
contains $0$ and generates, so Lemma K gives $kA+m\mathbb Z=\mathbb Z$. We have
$kD\le3mD/w<3Tm/100$. Put $b=\lfloor(Tm-kD)/D\rfloor\ge0$, and choose $z\in kA$ with
$z\equiv Tm-bD\pmod m$. Then $0\le Tm-bD-z<(k+1)D<4Tm/100$, so
$Tm-bD-z=jm$ with $0\le j<4T/100$. Thus $Tm$ is the value of a word of length at most
$b+k+j<R+7T/100<T$ ($H$ large), using $b\le Tm/D<R$. This contradicts (ii). $\square$

*Lemma W5.* Let $P$ be the set of letters occurring in $c(x)$ for some
$x\in\Lambda$. Then $|P|\le1452D/T$.

*Proof.* Letters in $[1,2m]$: each residue modulo $m$ has at most three
representatives there, so there are at most $3w\le300D/T$ of them.

Now consider $a\in P$ with $a>2m$. Fix $x_a\in\Lambda$ with $a$ in $c(x_a)$, and a
letter $t_a$ of multiplicity $\ge T$ in $c(x_a)$. By maximality of $m$,
$t_a\le m<a$. For $i\ge1$ with $Y=2^im\le D$, let $P_Y=P\cap[Y,2Y)$,
$K=\min(T,\lfloor Y/2m\rfloor)\ge1$, and
$Z=\{a+kt_a:a\in P_Y,1\le k\le K\}$. Each word $e_a+ke_{t_a}\le c(x_a)$ is canonical
(W1). If two of them have equal values, they are equal words. The only letter
above $2m$ then identifies $a$, and the length identifies $k$. So
$|Z|=K|P_Y|$. Moreover $Z\subseteq[Y,3Y)$, since $kt_a\le Km\le Y/2$. Each
$z=a+kt_a$ satisfies $z>a\ge Y\ge(k+1)m$.

* If $Y\ge Tm/12$, then $K\ge\lfloor T/24\rfloor\ge T/25$, and
  $|P_Y|\le|Z|/K\le50Y/T$.
* If $Y<Tm/12$, then $K=\lfloor Y/2m\rfloor\ge Y/(4m)$ and
  $u=\lfloor Tm/(6Y)\rfloor\ge2$.

  *No sum of $r\in[1,u]$ elements of $Z$ is divisible by $m$.* Suppose
  $z_1+\dots+z_r=jm$. Then $1\le j<3Yu/m\le T/2$. Concatenating the words of the
  $z_s$ gives a word of value $jm$ and length $\sum(k_s+1)<\sum z_s/m=j$,
  contradicting W4(ii).

  Let $U=\{0\}\cup(Z\bmod m)$ and let $G'$ be the subgroup it generates. If
  $(u-1)U=G'$, then for $z\in Z$ the residue $-z$ is a sum of at most $u-1$
  elements of $Z$ (or $0$). This gives a sum of between $1$ and $u$ elements of $Z$
  divisible by $m$, which is impossible. So Lemma K gives
  $|U|<2m/(u-1)\le4m/u\le48Y/T$, using $u\ge Tm/(12Y)$. Each residue class has at
  most $3Y/m$ elements in $[Y,3Y)$. Hence $|Z|\le144Y^2/(Tm)$ and
  $|P_Y|\le|Z|/K\le576Y/T$.

Summing over dyadic $Y\le D$ gives at most $1152D/T$. Adding the $300D/T$ letters in
$[1,2m]$ completes the proof. $\square$

**Step 4 (retained set).** For $a\in A$ write $a=r+mt$ with $0\le r<m$. Its block is
the set of $a'\in A$ with the same $r$ and with $\lfloor t'/\tau\rfloor=\lfloor t/\tau\rfloor$.
Within a block, elements differ by multiples of $m$, and by at most $(\tau-1)m$. Let
$E$ be the set of minima and maxima of the nonempty blocks, and put
$A'=P\cup E\cup\{0\}$. Note that $m\in P$.

Each residue class meets $[0,D]$ in at most $D/m+1$ integers, so the number of nonempty blocks is
at most $w(D/(m\tau)+2)\le D/\tau+2w\le 3D/T+200D/T$ (using $w\le m$, $\tau\ge T/3$).
Hence $|A'|\le1+1452D/T+2\cdot203D/T\le1+1858D/T\le1+32000N/H$, using $T\ge H/17$ for $H$ large.

*Lemma W6.* For $h\in I$, $hA'\cap[0,X)=hA\cap[0,X)$.

*Proof.* The inclusion $\subseteq$ holds since $A'\subseteq A$. Conversely, let
$x\in hA\cap[0,X)$, so $\ell(x)\le h\le H$.

If $\ell(x)\ge H/4$, then $x\in\Lambda$ and $c(x)$ uses only letters from
$P\subseteq A'$. Padding with zeros shows $x\in hA'$.

If $\ell(x)<H/4$, let $b_1,\dots,b_n$ ($n<H/4$) be the letters of $c(x)$, and let
$b_s^\pm$ be the extremes of the block of $b_s$. Put
$E_i=\sum_{s\le i}(b_s^+-b_s)+\sum_{s>i}(b_s^--b_s)$. Then $E_0\le0\le E_n$, all $E_i$
are multiples of $m$, and $0\le E_i-E_{i-1}\le(\tau-1)m$. Let $i^*$ be the largest
index with $E_{i^*}\le0$. Then $-E_{i^*}=jm$ with $0\le j\le\tau-1$: either $i^*=n$
and $E_n=0$, or $-E_{i^*}<E_{i^*+1}-E_{i^*}$. So $x$ is the sum of the $n$ rounded
letters ($b_s^+$ for $s\le i^*$, $b_s^-$ otherwise, all in $E\subseteq A'$) and $j$
copies of $m\in A'$. That is $n+j<H/4+H/32<h$ terms. Padding with zeros finishes. $\square$

By W6, $\lambda_A|_I$ is determined by $A'$ (with $X=RD$ known), and $A'$ is a subset
of $[0,N]$ of size at most $1+32000N/H$. This proves (★) and Proposition 1. $\blacksquare$

## 3. Upper bound: $\nu(H)\le24(H+1)^2$

**Theorem 2.** Let $m_1,\dots,m_H\in\mathbb Z$ and $K=\sum|m_h|$. There are
$A,B\subseteq[0,6D]$ with $D\le4(H+1)K+1$ and $|hA|-|hB|=m_h$ for $1\le h\le H$. For
sign vectors, $K=H$ and $6D\le24(H+1)^2$.

*Proof.* Put $m_{H+1}=m_{H+2}=0$ and $\gamma_r=m_r-2m_{r+1}+m_{r+2}$ for
$1\le r\le H$. Then $\sum|\gamma_r|\le4K$, and by double summation
$$
m_h=\sum_{r=h}^H(r-h+1)\gamma_r .
$$
For $c:[1,H]\to\mathbb Z_{\ge0}$ let $L(c)$ be built as follows. Start at $0$. For each
$r$ and each of $c_r$ copies, step forward by $r+1$. Then add every integer from the
last point $S(c)=\sum c_r(r+1)$ up to $D$. Thus $L(c)\subseteq[0,D]$ contains $0$ and
$D$, and its complement in $[0,D]$ consists of exactly $c_r$ runs of $r$ consecutive
integers for each $r$. Let $L_1=L(\gamma^-)$ and $L_2=L(\gamma^+)$, where
$\gamma^\pm_r=\max(\pm\gamma_r,0)$, and take
$D=\max(S(\gamma^+),S(\gamma^-),1)\le(H+1)4K+1$.

Let $t=\lceil\sqrt D\rceil$, $X_0=[0,t-1]\cup\{jt:0\le jt\le D\}$ and
$X=X_0\cup(D-X_0)$. Then $X+X=[0,2D]$: we have $X_0+X_0\supseteq[0,D]$, and
$(D-X_0)+(D-X_0)\supseteq[D,2D]$. Let $C_i=X\cup(D+L_i)\cup(2D+X)\subseteq[0,3D]$,
$M=3D$, and $A_i=\{0,1\}\cup(M+C_i)$. Take $A=A_1$ and $B=A_2$.

Since $0,M\in C_i$ and the three buffer pairs give $[0,2D],[2D,4D],[4D,6D]$, we have
$2C_i=[0,2M]$. By induction $jC_i=[0,jM]$ for $j\ge2$. Splitting by the number $j$
of summands from $M+C_i$,
$$
hA_i=[0,h]\ \cup\ (M+C_i+[0,h-1])\ \cup\ V_h,\qquad
V_h=\bigcup_{j=2}^h[jM,2jM+h-j]=[2M,2hM]
$$
(with $V_1=\emptyset$; consecutive layers overlap since $2jM+h-j+1\ge(j+1)M$).
The middle layer lies in $[M,2M+h-1]$, and its part in $[2M,2M+h-1]$ lies in $V_h$
when $h\ge2$. So $hA_i=[0,h]\cup(M+W_i)\cup V_h$ with
$W_i=(C_i+[0,h-1])\cap[0,3D)$.

Next, $L_i+[0,h-1]=[0,D+h-1]\setminus G_i(h)$. Here a gap $\{p+1,\dots,p+r\}$ of $L_i$
leaves uncovered exactly $\{p+h,\dots,p+r\}$, of size $\max(0,r-h+1)$. So
$D+G_i(h)\subseteq[D+h,2D)$, which is disjoint from $X+[0,h-1]\subseteq[0,D+h-1]$ and
from $2D+X+[0,h-1]$. Hence $W_i=\Omega\setminus(D+G_i(h))$ for a set $\Omega$ that does
not depend on $i$ and contains $D+G_i(h)$.

* If $h<M$: the three pieces of $hA_i$ are disjoint, so
  $$
  |hA|-|hB|=|G_2(h)|-|G_1(h)|=\sum_r\max(0,r-h+1)(\gamma_r^+-\gamma_r^-)=m_h .
  $$
* If $h\ge M>D$: every gap has length $r\le D-1<h$, so $G_i(h)=\emptyset$ and
  $hA=hB$. Also $\gamma_r\ne0$ forces $r<D\le h$, so $m_h=0$.

Finally $A,B\subseteq[0,2M]=[0,6D]$. $\square$

## 4. Finite checks (exact integer arithmetic)

* `checks/check_upper.py [HMAX]` builds the Theorem 2 sets for **every**
  $m\in\{\pm1\}^H$ with $H\le9$ and computes $|hA|,|hB|$ exactly with bitsets.
  Run as `python3 checks/check_upper.py 9`. Expected output: lines
  `H=h: all 2^h sign vectors realized exactly; max element 6h(h+1) <= 24(h+1)^2`
  (for example, `H=9: ... max element 540 <= 2400`). This passed.
* `checks/check_lower_logic.py [trials] [seed]` takes random normalized sets and
  computes $\ell$ and canonical words by dynamic programming. It checks W1 and W2 on
  samples. It also checks the strip identity W6 exactly, with $A'$ built as in
  Step 4, whenever the hypothesis of W3 holds for the chosen small $T$. Run as
  `python3 checks/check_lower_logic.py 300 2`. Expected output:
  `results: {'ok': 188, 'hypFail': 79} (all assertions passed)`. This passed. The
  check is a sanity test of the combinatorics only. The asymptotic bounds (W3, W4,
  W5) need large $H$ and are not tested numerically.

## 5. The remaining factor $\log H$: assessment and obstructions

**Which bounds hold.** The lower bound $cH^2/\log H$ and the upper bound
$24(H+1)^2$ are verified above. The draft `partials/r120-sumset-races/PROOF.md`
claims $\nu(H)\ll H^2/\sqrt{\log H}$. Its own finite script passes when rerun: 2,250
interval checks, 97,200 endpoint checks and 1,497 differential checks. However, I have
not refereed it in full, and it should be treated as unverified. In particular, I
have not checked these parts:
* the upper-endpoint description (§4 there, items 1–2), including the cap
  transitions;
* the claim that coding pairs are always swallowed together.

I did recheck the probabilistic coding lemma of its §2. The row and column weight
arithmetic for $q=s^2$ is right. The per-row string probability is
$O(2^{-q})$. The Chebyshev and union bounds, with failure probabilities
$O(2^{3q}/d)$ and $O(q2^{3q}/(sd))$ for $d\ge2^{8q}$, are right. The window and
candidate geometry inside blocks of $6q$ positions is right. Its variance bounds are
crude but sufficient. I found no error there.

The construction needs $q\ge9$ with $q\le(\log_2H)/40$, that is $H\ge2^{360}$, so it
cannot be tested at its true scale.

**Where the lower bound could lose.** In Proposition 1 the entire loss is the
$\log_2 N\approx2\log_2H$ bits used to write each of the $O(N/H)$ retained elements.
I do not see how to reduce the number $O(D/T)$ of retained elements, so the lower
bound would improve only if
the strip counts depend on the retained set through a statistic with
$H^{o(1)}$ states per element.

The draft construction points the other way. Its sets live in a planar grid
$\{1+qx+m(w+y)\}$ with $q\asymp\log H$ residue "slices". There, one cost parameter
at one position changes $|hA|$ at about $q$ widely separated times, reading a
different neighbouring bit at each. So a single element carries about $\log H$
independent bits of the suffix sequence. If that structure is correct, the same
family **without** its coding overhead already gives about $2^{cH}$ distinct suffix
size vectors at diameter $O(H^2/\log H)$. That would make Proposition 1 sharp at this
scale, and then no argument that only counts suffix size vectors can beat
$H^2/\log H$. I have not proved this, and it is a heuristic. My assessment is that
**the upper bound is the side that should move**, and that the target is
$\nu(H)\asymp H^2/\log H$.

**Precise obstruction for the coding route.** In the draft, the request at each cost
value $a$ is an arbitrary vector $z\in\{-1,0,1\}^q$. It must be written as a signed sum
of $s$ binary masks drawn from a common supply of windows of a random 0/1 sequence.
For the supply to suffice up to constant factors, each mask must have near-uniform
law: every string with probability $O(2^{-q})$, that is, entropy $q-O(1)$. If the
column sums of the $s$ masks are fixed by $z$ to two values differing by one (up to
the fixed all-ones corrections), then each mask's coordinate means are
$\tfrac12\pm\Theta(1/s)$ on about $q$ coordinates. Its entropy is then at most
$q-\Omega(q/s^2)$. This forces $s\gtrsim\sqrt q$, which is exactly the
$\sqrt{\log H}$ loss.

To reach $H^2/\log H$, one would need $O(1)$ masks per request with a **non-uniform
supply** tailored to the demand. The supply is the multiset of length-$q$ windows of a
single string, that is, a path flow in the de Bruijn graph $B(2,q-1)$. Rebalancing an
arbitrary demand there can cost a factor $q$, for example for many copies of a
string with no self-overlap. So the representation of the requests must be chosen to
be de Bruijn friendly. I did not find such a scheme. This is the concrete open step.

Only signs are required, not exact values $m_h\in\{\pm1\}$, and this does not help
directly. With $s$ masks and a sign constraint per coordinate, the coordinate bias
is $\asymp s^{-1/2}$, which is worse.

## 6. Corrections to the source drafts

* near-quadratic.md: the inequality $k<3T/100$ in the proof of $w\le100D/T$ uses
  $m\le D$, which was implicit. The bound $j<4T/100$ uses $(k+1)D=kD+D$. The
  "fewer than $j$ letters" step needs $z>(k+1)m$, which holds because $z>a\ge Y$.
  No mathematical change was needed.
* QUADRATIC construction: the case $h\ge M$ (the base interval $[0,h]$ reaching the
  middle layer) was argued only for $h>D$. Here it is handled by showing
  $hA=hB$ outright. Disjointness of the varying holes from $X+[0,h-1]$ is shown via
  $D+G_i(h)\subseteq[D+h,2D)$.

## 7. Steps most likely to be wrong

1. Lemma W5, in the case $Y<Tm/12$: the residue-group argument. I checked it twice,
   but it is the least standard step.
2. Lemma W1 (heredity under the lexicographic tie-break), on which W2, W5 and W6 rest.
   It is tested numerically.
3. The bookkeeping in (★): the vector on $I$ must be determined by
   $(D,A',A'_{\rm refl})$ and the constants. The parameter $R$ depends only on
   $(N,H)$.
