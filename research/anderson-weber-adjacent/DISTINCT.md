# Three locations with distinct homes: the sharp additive term for rare detection

**Proposed partial result, not the full overlooking conjecture.** For the distinct-home convention of [Weber, §4](https://www.statslab.cam.ac.uk/~rrw1/research/K3%20revised.pdf#page=10), let $R(q)$ be the infimum of the mean number of **subsequent** visits until detection. Symmetric players with private randomized strategies have no shared labels, start at known distinct physical locations and on each subsequent visit detect a co-location independently with probability $q$. This differs from the original [Anderson–Weber §4.2](https://www.statslab.cam.ac.uk/~rrw1/publications/Anderson%20-%20Weber%201990%20The%20rendezvous%20problem%20on%20discrete%20locations.pdf#page=10) convention of possible overlooking even on the first visits. [Long's overlooking note](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/overlooking.md) bounds the unrestricted distinct-home value between $\max(5/(2q),3/q-1)$ and $3/q-1/2$ and gives exact optimality among independently redrawn two-visit block laws.

**Theorem.** For $0<q<1$ put $u=-\log(1-q)/3$. Then
$$
 \frac1{1-e^{-u}}+
 \frac{(u^2/2+u^3/24)e^{-u}}{(1-e^{-u})^2}
 \le R(q)\le 3/q-1/2 .
$$
In particular $R(q)=3/q-1/2+O(q)$, so Anderson–Weber is asymptotically optimal even in the additive constant. This does not imply exact optimality for any fixed $0<q<1$.

## A scalar minorant

For all real $x,v$,
$$
 e^x\cosh(v)\ \ge\ 1+x+x^2/2+x^3/6+v^2/6.                 \tag{1}
$$
By symmetry take $v\ge0$. For $x\ge-1$, the cubic Taylor lower bound and $\cosh(v)\ge1+v^2/2$ suffice since $e<3$. Otherwise put $s=-x\ge1$ and $p(s)=1-s+s^2/2-s^3/6$.

For $0\le v\le1$ use $\cosh(v)\ge1+v^2/2$: it suffices to check $e^{-s}(1+v^2/2)-v^2/6\ge p(s)$ at $v=0,1$ by affinity in $v^2$. The first is Taylor's inequality. At $v=1$ use $3e^{-s}/2\ge e^{1-s}/2$ and observe
$$
 e^{1-s}/2-1/6-p(s)\ge0,
$$
since equality holds at 1 and $-p'(s)=(1+(s-1)^2)/2\ge 1/2$.

For $v\ge1$ replace the left side of (1) by the lower bound $e^{v-s}/2$. We have just checked the endpoint $v=1$. As $v\to\infty$ this bound dominates the quadratic. Any interior minimum of the difference satisfies $s=v-\log(2v/3)=:s(v)$; there six times the difference equals
$$
 D(v)=2v-v^2-6+6s(v)-3s(v)^2+s(v)^3 .
$$
We have $D(1)\ge0$ by the endpoint check and
$$
 D'(v)=(1-1/v)\big(3+3(s(v)-1)^2-2v\big)\ge0 .
$$
Indeed for $v\le3/2$ this is immediate, while for $w=2v/3-1\ge0$,
$s(v)-1=1/2+3w/2-\log(1+w)\ge(1+w)/2\ge\sqrt w$.
This proves (1).

## Difference moments

Label the three locations by $\mathbb F_3$. Pre-sample the two players' infinite schedules along the history with no detection. Relative to their own physical homes, the sequences of displacements $X,Y$ are independent copies, independent of the home difference. Indeed each player has a private ordering of the two non-home labels, uniform under reflection. Co-location occurs when $X_j-Y_j$ equals the home difference (with the appropriate sign), which is one of $1,-1$. These two orientations give equal expected survival by swapping the players.

Write $\omega=e^{2\pi i/3}$ and
$$
 V=\sum_{j=1}^t\omega^{X_j-Y_j}=A+iB .
$$
The two possible counts of co-locations among the first $t$ visits are $(t-A)/3\pm B/\sqrt3$. Thus the probability of no detection through $t$ is
$$
 e^{-tu}\,\mathbb E[e^{uA}\cosh(\sqrt3\,uB)] .
$$
For every pair of nonnegative integers $a,b$, the moment $\mathbb E V^a\bar V^b$ is real and nonnegative: expanding gives a sum over index tuples of terms
$$
 \left|\mathbb E\omega^{X_{j_1}+\cdots+X_{j_a}-X_{k_1}-\cdots-X_{k_b}}\right|^2.
$$
In particular $\mathbb E A\ge0$, $\mathbb E|V|^2\ge t$ by the diagonal terms and $\mathbb E A^3\ge t/4$ by the all-equal triples in $\mathbb E(V^3+\bar V^3)/8$. No temporal independence is assumed.

Apply (1) with $x=uA,\ v=\sqrt3\,uB$. Survival is at least $e^{-tu}(1+t u^2/2+t u^3/24)$, proving the lower bound on summing from $t=0$. Its expansion is $3/q-1/2-5q/24+O(q^2)$. For the upper bound take independent two-visit blocks $(U,-U)$ of relative displacements, $U$ uniform. The difference of the two players' $U$ values is uniform, so the block has detection probability $2q/3$ and mean time spent $2-q/3$, giving the asserted $3/q-1/2$.
