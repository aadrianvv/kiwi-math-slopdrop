# A smaller upper bound for unit-density online knapsack, sharp with one exceptional date

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

For independent requests in a fixed order the proposed
$(1-e^{-2})/2$ guarantee against the ex-ante capacity LP fails. The upper
bound below is sharp even allowing arbitrary distributions at all dates, if
at most one date may have a positive size below one half. We do **not**
settle the unrestricted optimum or disprove an i.i.d.-only conjecture.

### Problem and benchmark

See [ORdős 067](https://github.com/ordos-problems/ordos-problems.github.io/blob/3725a069dd8646288b92a6d29604a254f77c74fc/problems/online-knapsack-unit-density-tight-guarantee.html#L318-L336), specifically the full
statement rather than the abbreviated title. It allows known independent,
possibly different request distributions in a fixed order. In the underlying
paper of Jiang, Ma and Zhang
[arXiv:2107.02058v4](https://arxiv.org/pdf/2107.02058v4), use (3) and
§5.2, Proposition 3 and the paragraph following it: the paper gives a
$0.3557$ guarantee and the upper bound $(1-e^{-2})/2$, leaving tightening
as future work. It is the problem listing, not that proposition, that
identifies the upper endpoint as conjectural.

With one unit-capacity resource, request $i$ has size and reward
$S_i\in[0,1]$. Decisions are immediate and irrevocable and the realized
total accepted size cannot exceed 1. Write $V$ for the optimal online
expected reward and $M=\sum_i E S_i$. The objective and capacity left
side in the ex-ante LP are identical, so its value is
$\mathrm{UP}=\min(1,M)$, attained by uniform fractional thinning if
needed. This is not the expected offline integral optimum.

### Upper bound

Put
$$
 \alpha=\frac{e-1}{2e-1}=0.387300\ldots.
$$
First offer $\alpha$ deterministically. The next $N$ requests each
independently have size $y>1-\alpha$ with probability
$(1-\alpha)/(Ny)$, zero otherwise. Thus $M=1$. Positive sizes never
fit together, so the exact optimum is
$$
 \max\left\{\alpha,\ y\left[1-\left(1-\frac{1-\alpha}{Ny}\right)^N\right]\right\}.
$$
Let $N$ tend to infinity and then $y$ decrease to $1-\alpha$. Both
branches tend to $\alpha$ since $\alpha=(1-\alpha)(1-e^{-1})$.
Consequently $\inf V/\mathrm{UP}\le\alpha$.

A finite rational refutation uses first size $2/5$ and ten subsequent
requests of size $5/8$ with probability $12/125$ each. The LP is again
one. Waiting gives $(5/8)(1-(113/125)^{10})<2/5$ since
$25\cdot113^{10}>9\cdot125^{10}$, so the ratio is exactly $2/5$,
strictly below $(1-e^{-2})/2$.

### A sharp lower bound for one exceptional date

Suppose at all but at most one date the size lies in
$\{0\}\cup[1/2,1]$ almost surely. Then
$$
 V\ \ge\ \alpha\min(1,M).
$$
The exceptional date need not be first, need not be deterministic,
and may itself mix small and large requests.

For $0\le v\le\alpha$ set
$$
 \psi_a(v)=-a\log(1-v/a)\quad(a>v),\qquad
 F(v)=v+\psi_{1-v}(v).
$$
The key identities are $F(0)=0$, $F(\alpha)=1$ and
$$
 F'(v)=1+\log\frac{1-2v}{1-v}+\frac1{1-2v}
       \ \ge\ \frac1{1-2v},\qquad
 F''(v)=\frac{1}{(1-v)(1-2v)^2}>0.
$$
Thus it suffices to show $M\le F(V)$ whenever $V\le\alpha$, since
convexity gives $F(V)\le V/\alpha$ on this interval.

For any suffix let $W(c)$ be the optimal expected reward with capacity
$c$, $v=W(1)$, and let $M_0$ be its total expected offered size. On
prepending an independent request $S$, its increment in the unit-capacity
optimum is the expectation of
$$
 D(s)=(s+W(1-s)-v)_+.
$$
For any $s\ge 1/2$,
$$
 F'(v)D(s)\ge(s-v)/(1-2v)\ge s.
 \tag{1}
$$
It follows by convexity that $M_0\le F(v)$ is preserved by prepending
any nonexceptional date as long as the new optimum does not exceed
$\alpha$. We prove the corresponding statement for prepending an
exceptional date to a suffix of entirely nonexceptional dates.

Fix such a suffix, put $a=1-v$, and let $M_H$ denote its expected load
from realized sizes lying in a set $H$. First,
$$
 M_0\le\psi_{1/2}(v)<1.
 \tag{2}
$$
Indeed, build the suffix backwards. If the current unit-capacity value is
$u\le v$, a size $y\ge1/2$ adds at least $y-u$ on that realization, so
the increment in $\psi_{1/2}$ covers its expected size by convexity and
$\psi'_{1/2}(u)=1/(1-2u)$. Finally $\alpha<2/5$ gives
$\psi_{1/2}(\alpha)<\tfrac12\log5<1$. The same argument with
$\psi_a$ covers all but at most the fraction
$$
 \max\left(0,1-\frac{1-u/y}{1-u/a}\right)
 \le \frac{v(a-y)_+}{y(1-2v)}
$$
of each realized size $y\ge1/2$. This is at most $v$ (attained in
the last expression at $y=1/2$), and vanishes for $y\ge a$.
All these charges are averaged over the current request before passing
to the next date, so no deterministic-size assumption is made.

Now fix a possible exceptional size $0<s<1/2$. Write $c=1-s$ and
$H=[1/2,c]$, $G=(c,1]$. The last charge estimate gives
$$
 M_0\le\psi_a(v)+vM_H+
                  \frac{2v}{1-2v}(s-v)_+ M_G .
 \tag{3}
$$
Also $vM_H\le W(c)$: repeat the proof of (2) for only the offers in
$H$, with capacity $c$ and all others treated as zero. This shows
$M_H\le\psi_{1/2}(W(c))$ since every such offer fits individually.
By convexity of $\psi_{1/2}$ on $[0,v]$ and (2)'s numerical estimate,
$v\psi_{1/2}(W(c))\le W(c)\psi_{1/2}(v)\le W(c)$.

If $s\le v$ then
$s-F'(v)D(s)\le v-W(c)$ since $F'(v)\ge1$.
If $s>v$ then
$$
 s-F'(v)D(s)
 =v-(F'(v)-1)(s-v)-F'(v)W(c)
 \le v-\frac{2v}{1-2v}(s-v)-W(c).
$$
In both cases (2) and (3) imply
$M_0+s\le F(v)+F'(v)D(s)$. This also holds for $s=0$ and $s\ge1/2$
by (1) and $M_0\le F(v)$, already proved for nonexceptional suffixes.
Average over $S$ and use convexity of $F$ to obtain the desired bound
for the new suffix. Prepending the earlier nonexceptional dates finishes
the proof. The upper-bound sequence belongs to this restricted class.
