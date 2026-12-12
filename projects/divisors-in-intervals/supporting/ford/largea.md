# The part with more than $r$ divisors of the smooth factor

Fix $r\ge1$. Suppose $y$ is sufficiently large in terms of $r$,
$y^{100(r+2)}\le z\le\sqrt x$. Write $n=a b c$ according as the prime factors are in $[2,y],(y,z],(z,\infty)$, respectively. Uniformly in this range, the contribution to $H_r(x,y,z)$ from $\tau(a)>r$ is
$$
             \ll_r \frac{x}{\log z}(\log\log y)^{v_2(r)+1}.
\tag{1}
$$
This is at most the order of the general lower bound from Ford's Theorem 5, (1.7), for $r\ge2$, using $H(x,y,z)\asymp x$ here from his Theorem 1. For $r=1$ use Theorem 4.

Put $R=y^{r+1}$, $Z=y^{10(r+2)}$, $L=\log z$, $L_0=\log Z$. We shall compare to the fixed-power estimate
$$
 \frac{H_r(X,y,Z)}X\ll_r
        \frac{(\log\log y)^{v_2(r)+1}}{L_0}
                 \qquad(X\ge Z^{9/5}).
\tag{2}
$$
This follows from Ford's Theorem 5, (1.6), or Theorem 4 for $r=1$, since $Z\le X^{5/8}$, $yZ\le X^{3/4}$ and $H(X,y,Z)\le X$.

## The prime intervals

Necessarily $a\le R$, since otherwise the first partial product of successive prime factors exceeding $y$ and its next $r$ successors give $r+1$ distinct divisors in $(y,y^{r+2}]$. If $p\mid b$ and $p\le z/R$, then the $\tau(a)>r$ products of $p$ by divisors of $a$ are all in $(y,z]$, impossible. Discard integers with $p^2\mid b$, at cost
$$
                 \ll x\sum_{m>z/R}m^{-2}\ll xR/z.
$$
Thus $b$ has $k\le r$ distinct primes $p$, all in $(z/R,z]$. Any product of two such primes exceeds $z$.

For $w\in\{z,Z\}$ and integers $1\le t\le\lfloor R\rfloor$ let
$$
 I_t(w)=\left(\frac w{t+1},\frac wt\right].
$$
The possible primes in $b$ lie in these intervals for $w=z$. We may include each interval in full, including the last. Throughout these intervals all primes exceed $y$ and every product of two exceeds $w$, since $w/(R+1)>\sqrt w$. For any $k$ distinct primes with intervals $t_1,\dots,t_k$, the number of divisors in $(y,w]$ of $a$ times their product, further multiplied by any integer having all prime factors above $w$, equals
$$
      \#\{d\mid a:d>y\}+\sum_{i=1}^{k}\#\{d\mid a:d\le t_i\}.
\tag{3}
$$
In fact $\lfloor w/p\rfloor=t_i$ throughout $I_{t_i}(w)$. Thus the condition of having exactly $r$ such divisors is preserved by switching from $z$ to $Z$.

The number $N_t(w)$ of primes in $I_t(w)$ satisfies uniformly
$$
 N_t(w)\asymp\frac{w}{t(t+1)\log w},
 \qquad
 \sum_{p\in I_t(w)}p^{-1}\asymp\frac1{(t+1)\log w}.
\tag{4}
$$
Indeed $T=w/t\ge w^{9/10}$ and the length $T/(t+1)\ge T^{3/4}$ for large $y$. Use the classical prime number theorem in short intervals at length at least $T^{3/4}$. Alternatively, the two-sided bounds follow directly from the short-interval version of Ford's Lemma 2.3 described immediately before that lemma (using Baker, Harman and Pintz, *The difference between consecutive primes. II*, Proc. London Math. Soc. 83 (2001), 532–562). Take its sifting parameter $\sqrt T$, so the surviving integers in our interval are exactly the primes. Every prime in the interval lies between $T/2$ and $T$. In particular $\min_t N_t(w)\to\infty$.

For each multiset of $k\le r$ interval indices let $N(w)$ be the number of unordered choices of distinct primes with that multiset, and $S(w)$ their summed reciprocal product. By (4),
$$
 N(z)\ll_r (z/Z)^k(L_0/L)^k N(Z),\qquad
 S(z)\ll_r (L_0/L)^k S(Z).
\tag{5}
$$
In a cell of multiplicity $m$ we have $\binom{N_t(w)}m\asymp_r N_t(w)^m$, so distinctness is harmless. Empty choices have $N(w)=S(w)=1$.

## The case $c>1$

For fixed $a,b$, the number of possibilities for $c>1$ is $O(x/(abL))$ by Ford's Lemma 2.3 applied with upper endpoint and length $x/(ab)$ when $x/(ab)>z$. Otherwise there are no possibilities. Fix $k$ and sum over admissible $a\le R$ and multisets satisfying (3) with count $r$. The original count divided by $x$ is at most
$$
            \ll\frac1L\sum_{a,\mathrm{multiset}}\frac{S(z)}a.
$$
At $Z$, take $X=Z^{k+2}$. For every corresponding choice $b'$ of primes, $X/(ab')\ge Z^2/R$, so there are $\gg_r X/(ab'L_0)$ choices of a prime $c'>Z$ in the upper half of $[1,X/(ab')]$ by the prime number theorem. Each constructed integer $ab'c'$ contributes to $H_r(X,y,Z)$ by (3), with no duplication by the prime ranges and use of multisets. Hence
$$
 \frac1{L_0}\sum_{a,\mathrm{multiset}}\frac{S(Z)}a
       \ll_r\frac{H_r(X,y,Z)}X.
$$
By (5) the normalized original count is therefore
$$
         \ll_r (L_0/L)^{k+1}\frac{H_r(X,y,Z)}X .
$$
This handles $k=0$ as well.

## The case $c=1$

The terms with $k=0,1$ have $n\le Rz\le xR/z$. For each $2\le k\le r$, take
$$
                         X=2^k x(Z/z)^k.
$$
We may assume some original example exists, so $x\ge(z/R)^k$ and $X\ge (Z/R)^k\ge Z^{9/5}$. Retain exactly those pairs of $a$ and a multiset for which at least one original $ab\le x$ occurs. Each corresponding product $b'$ at $Z$ satisfies $ab'\le X$, since matching primes by cell gives $p'\le 2(Z/z)p$. By (3) all these $ab'$ are counted at $Z$, again without duplication. Thus the original count divided by $x$ is at most
$$
 \frac1x\sum_{a,\mathrm{multiset}}N(z)
 \ll_r \frac{(z/Z)^k}{x}(L_0/L)^k H_r(X,y,Z)
 \ll_r (L_0/L)^k\frac{H_r(X,y,Z)}X .
$$
In each case there is at least one factor $L_0/L$. Applying (2), summing over $k$, and absorbing the two errors $O(xR/z)=o(x/L)$ gives (1).
