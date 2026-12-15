# The sharp Markov factor for a bounded number of distinct zeros

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r497.md). This is not peer review or formal verification.

Research draft, 14 December 2026.

Write $\|\cdot\|$ for the uniform norm on $[0,1]$. Let $A(n,m)$ be the supremum of $\|P'\|/\|P\|$ over nonzero **real-coefficient** polynomials of degree at most $n$ with at most $m$ distinct complex zeros, counted **without** multiplicity.

D. Benko and T. Erdélyi, [*Markov inequality for polynomials of degree $n$ with $m$ distinct zeros*](https://people.tamu.edu/~terdelyi/papers-online/benko.pdf#page=1), [J. Approx. Theory **122** (2003), 241–248](https://doi.org/10.1016/S0021-9045(03)00074-1), obtained $A(n,m)\le32\cdot8^m n$ and conjectured the bound $Cmn$ with $C$ absolute. See also [Erdélyi's survey, p. 12](https://people.tamu.edu/~terdelyi/papers-online/SP.pdf#page=12).

**Theorem.** Let $c>2$ be the unique solution of
$$
 \log(c-1)=\frac{c}{c-1}
 \qquad(c=4.59112\ldots).
$$
For every integer $m\ge1$,
$$
 \boxed{\displaystyle
 \sup_{n\ge m}\frac{A(n,m)}n
 =\lim_{n\to\infty}\frac{A(n,m)}n
 =2c^{m-1}.}
 \tag{1}
$$
In particular the conjecture is false: exponential dependence on the number of distinct zeros is necessary. The sharp constant concerns a bound **linear in the degree and uniform over degrees**, not an exact formula for $A(n,m)$ at each finite pair.

The defining equation has a unique solution by monotonicity. It is the maximizer of $\log(t-1)/t$ on $t>1$, with maximum $1/(c-1)$.

## 1. A short explicit counterexample

For $h\ge1$ take
$$
 P(x)=(1-x)^{4\cdot3^h}
       \prod_{j=0}^{h-1}(1-4^{h-j}x)^{3^j}.
$$
There are $h+1$ distinct zeros, the degree is $(9\cdot3^h-1)/2$, and $|P'(0)|=4^{h+1}$. We claim $\|P\|=P(0)=1$.

On $[0,4^{-h}]$ this bound is clear. Otherwise write $x=t4^{i-h}$ with $0\le i<h$, $1\le t\le4$. At roots there is nothing to check. In $\log|P(x)|/3^i$, terms indexed by $j\le i$ contribute at most
$$
 \sum_{d=0}^\infty 3^{-d}\log(t4^d)
 =\tfrac32\log t+\tfrac34\log4.
$$
All later terms together contribute at most
$$
 -t\left(\sum_{d=1}^{h-i-1}(3/4)^d+4(3/4)^{h-i}\right)=-3t
$$
by $\log(1-u)\le-u$. The sum is negative, proving the claim.

## 2. Merging the first two roots

First suppose
$$
 P(x)=\prod_{i=1}^m(1-x/x_i)^{p_i},
 \quad 0<x_1<\cdots<x_m,\qquad
 p_i\in\mathbb N,\quad \sum_i p_i=n .
$$
Roots larger than one are allowed. Set $q=-P'(0)=\sum_i p_i/x_i$ and $B=\log\|P\|\ge0$. We show by induction
$$
 e^{-B}q\le2n c^{m-1}.
 \tag{2}
$$
For $m=1$ use $1/x_1\le1+e^{B/n}$. For $m\ge2$ merge the first root into the second, preserving its multiplicity as an addition to $p_2$. Write $q_*,B_*$ for the merged polynomial's quantities and put
$$
 R=x_2/x_1,\quad q_0=\sum_{i\ge2}p_i/x_i,\qquad
 q_*=q_0+p_1/x_2 .
$$
We have
$$
 q\le Rq_*,\qquad B_*\le\max(0,B-p_1\log R).
 \tag{3}
$$
Indeed on $[0,2x_2]$ all the merged factors have modulus at most one. Beyond $2x_2$ the factor moved loses at least a ratio $R$ in modulus before exponentiation.

Set $t=c e^{B/p_1}$. If $R\le t$, (3) yields $e^{-B}q\le c e^{-B_*}q_*$, since $R e^{-B}\le c$ and $R^{1-p_1}\le1$. This gives (2). Suppose now $R>t$, so $B_*=0$. If $tx_1>1$ then $e^{-B}q\le e^{-B}n/x_1<cn$, sufficient. Otherwise evaluate the original product at $tx_1$. Using $-\log(1-u)\le u/(1-u)$,
$$
 p_1\log(c-1)+B\le p_1\log(t-1)
 \le B+\frac{tx_1}{1-t/R}\,q_0.
$$
Consequently
$$
 (1-t/R)\frac{p_1}{x_1}\le
 \frac{t}{\log(c-1)}q_0
 =t(1-1/c)q_0\le(t-1)q_0 .
$$
This says $q\le t q_*$. Hence again $e^{-B}q\le c e^{-B_*}q_*$, proving (2).

## 3. From the endpoint to the full interval

A useful consequence of (2) is that any real polynomial $Q$ of degree at most $N$ with at most $s\ge1$ distinct complex zeros satisfies
$$
 -\frac{d}{dx}|Q(x)|\le
 \frac{2N c^{s-1}}{1-x}\|Q\|
 \qquad(0\le x<1,\ Q(x)\ne0).
 \tag{4}
$$
Indeed write
$$
 Q(x+u)/Q(x)=\prod_i (1-\lambda_i u)^{p_i}
$$
over distinct zeros. Replace $\lambda_i$ by $\operatorname{Re}\lambda_i$; the linear coefficient is unchanged by conjugate pairing and the modulus can only decrease for real $u$. Then discard the nonpositive real slopes. This can only decrease the modulus on $u\ge0$ and increase the negative of the initial derivative. Apply (2) on $[0,1-x]$ by scaling. An empty product gives the assertion directly.

For $N,s\ge1$, (4) implies
$$
 \max_{0\le v\le1}v|Q(v)|
 \ge \frac{\|Q\|}{8N c^{s-1}+2}.
 \tag{5}
$$
Let $v_0=1/(4N c^{s-1}+1)$. If a maximum in modulus occurs at or beyond $v_0$, this suffices. Otherwise integrate (4) from a point of maximum to $v_0$, using absolute continuity of $|Q|$. The loss is at most $2N c^{s-1}v_0\|Q\|/(1-v_0)=\|Q\|/2$.

Now fix a nonconstant real polynomial $P$ of degree $\le n$ and at most $m$ distinct zeros. By continuity we only need to bound $|P'(x)|$ where $P(x)\ne0$. Reflect so $0\le x\le1/2$ and replace the reciprocal root parameters by their real parts **at this point** as in (4), keeping $P(x)$ as the prefactor. The projected polynomial has the same value and derivative at $x$, no greater norm, degree or number of distinct zeros, and all roots real. So it suffices to give the argument for this projected polynomial, still denoted by $P$.

If the roots all lie on one side of $x$, its derivative in modulus at $x$ is bounded by its derivative in modulus at the opposite endpoint. This follows by differentiating the product: the terms have a common sign and each magnitude is nondecreasing as one moves away from the roots. At that endpoint use (2), reflecting and normalizing as needed.

Suppose roots lie on both sides, so $n,m\ge2$. If the modulus is decreasing at $x$, the proof of (4) discards at least one distinct root, giving
$$
 |P'(x)|\le 2n c^{m-2}\|P\|/(1-x)\le 2n c^{m-1}\|P\|.
$$
For $1/10\le x\le1/2$ the classical Bernstein inequality on $[0,1]$ suffices in either direction:
$|P'(x)|\le n\|P\|/\sqrt{x(1-x)}\le(10/3)n\|P\|$.

Finally suppose $x\le1/10$ and the modulus is increasing. Write $P(x+u)/P(x)=R(u)Q(u)$, with the factors for roots left of $x$ in $R$ and the others in $Q$. Put $a=R'(0)>0$. We have $|P'(x)|\le a|P(x)|$ since $Q'(0)<0$, and $R(u)\ge a u$ on $u\ge0$. By (5) on the rescaled interval, as $Q(0)=1$,
$$
 \|P\|\ge |P(x)|a\max_{0\le u\le1-x}u|Q(u)|
 \ge\frac{|P'(x)|(1-x)}{8(n-1)c^{m-2}+2}.
$$
Since $8/0.9<2c$, this too implies the desired inequality. The zero-derivative case is immediate. This proves the upper bound in (1).

## 4. Sharpness at every fixed number of zeros

For $m=1$, $(1-2x)^n$ gives the answer. Otherwise write $h=m-1$, fix $1<b<c$, $1/2<a<1$, and set
$$
 K=\frac b{b-1}.
$$
For all sufficiently large $n$, take the largest positive integer $s$ with
$$
 K s^h+\sum_{i=0}^{h-1}s^i\le n .
$$
Thus $s\to\infty$, and $p=n-\sum_{i=0}^{h-1}s^i$ satisfies $p\ge Ks^h$ and $p/s^h\to K$. Set $R=sb$, $x_i=aR^{i-h}$ for $0\le i\le h$, and
$$
 P(x)=(1-x/a)^p\prod_{i=0}^{h-1}(1-x/x_i)^{s^i}.
$$
Again $\|P\|=1$ for all sufficiently large $n$. Indeed on $[0,x_0]$ every factor has magnitude at most one. On $[a,1]$ the modulus is nondecreasing, and its logarithm at $1$ is bounded by $p\log(1/a-1)+O_{a,b,h}(s^{h-1}\log s)<0$.

On an intermediate interval write $x=t x_i$, $0\le i<h$, $1<t<R$. The earlier factors, divided logarithmically by $s^i$, contribute at most
$$
 \sum_{d=1}^i s^{-d}\log(tR^d)
 \le \log R\sum_{d=1}^\infty (d+1)s^{-d}=o(1)
$$
uniformly. The later ones contribute at most
$$
 -t\left(\sum_{d=1}^{h-i-1} b^{-d}+K b^{-(h-i)}\right)
 =-\frac{t}{b-1}.
$$
Including the $i$th factor, the total is bounded by
$$
 \log(t-1)-\frac{t}{b-1}+o(1)
 \le -t\left(\frac1{b-1}-\frac1{c-1}\right)+o(1)<0
$$
uniformly. This proves the norm claim.

Finally
$$
 \frac{|P'(0)|}{n}
 =\frac{s^h}{an}\left(\sum_{i=0}^{h-1} b^{h-i}+\frac{p}{s^h}\right)
 \longrightarrow \frac{b^h}{a},
$$
since $\sum_{d=1}^h b^d+K=K b^h$. Let $a\downarrow1/2$ and $b\uparrow c$. This proves (1).
