# The penultimate-singleton inequality at every size

**Computer-assisted research draft, 12 December 2026.** This note uses the [path decomposition](../r117-cyclic-pattern-avoidance/PROOF.md) and a separate [finite certificate](checks/laudone.py). The finite calculation is part of the proof.

Let $A_N$ count cyclic $(132,213)$-avoiders whose last layer has size 1. Let $L_N$ count those whose penultimate layer has size 1. This latter sequence is called $|B_N|$ by [Robert Laudone](https://arxiv.org/abs/2607.21466v1).

**Theorem (Laudone, Conjecture 4.12).** For every $N\ge3$,

$$
L_N\ge A_{N-2}.
$$

Equality holds exactly at $N=3,5$.

The main asymptotic result implies this for sufficiently large sizes. To cover every size we truncate a renewal series. Only two coefficients of an auxiliary series are negative. A count of unfinished diagrams controls their contribution.

## 1. Reduction to coefficient signs

By [Laudone, Lemma 4.8](https://arxiv.org/abs/2607.21466v1), $A_{N+2}=A_N+L_N$ in the range we need. Indeed, for a composition ending in 1, the first part $a$ exceeds 1. The two reductions, before reversal, are

$$
(2,S,1)\mapsto(1,S),\qquad (a,S,1)\mapsto(a-2,1,S)\quad(a>2).
$$

They preserve cyclicity in both directions by Laudone's Theorem 3.2 and have the indicated target classes after reversal. We need $A_{N+2}-A_N-A_{N-2}\ge0$.

Write $P(x)$ and $G(z)$ as in Sections 1–2 of the [main proof](../r117-cyclic-pattern-avoidance/PROOF.md). Separate the contributions by parity,

$$
g(x)=\sum_{j\ge1}[z^{2j}]G(z)\,x^j,\qquad
h(x)=\sum_{j\ge1}[z^{2j-1}]G(z)\,x^j.
$$

Then
$$
\sum_{n\ge0} A_{2n+2}x^n=1+\frac{g(x)}{1-P(x)},\qquad
\sum_{n\ge0} A_{2n+1}x^n=1+\frac{h(x)}{1-P(x)}.
$$

In either series we need nonnegative coefficients at degrees $n\ge2$ after multiplication by $1-x-x^2$.

Let $M=27$ and use a subscript $*$ for truncation through degree $M$. Define
$$
E(x)=\frac{1-x-x^2}{1-P_*(x)},\qquad e_n=[x^n]E(x).
$$

For $f=g,h$ it suffices to show
$$
[x^n] E(x)f(x)\ \ge\ {\bf1}_{n=2}\qquad(n\ge0). \tag{1}
$$
Indeed, the factor $(1-P_*)/(1-P)=1+(P-P_*)/(1-P)$ has nonnegative coefficients and constant term 1. Multiplying by it preserves this lower bound, which absorbs the $-x^2$ contribution from the initial 1. A strict bound in (1) at degree $n$ gives strictness in the theorem for $N=2n$ if $f=g$ and $N=2n-1$ if $f=h$.

## 2. Counting prefixes

Recall that $G$ is counted by paths on $m\ge2$ vertices, beginning with a top singleton and having neither common cuts nor adjacent cuts in opposite rows. Each diagram has a last internal cut $i\ge1$. Read the two rows' internal cuts together from left to right. At a cut $i$, retain only the blocks already ended in each row. The last cut in the opposite row is $i-w$ (use 0 if necessary), so the last $w$ vertices have a still missing incidence in that row. Call these incidences sockets.

Each closed odd block gives one permanent endpoint. A valid prefix has at most two such endpoints and has no component without a socket, since a further vertex will be added. In particular it has no cycle. Every component therefore pairs two sockets or connects a socket to a permanent endpoint. This convention includes an isolated vertex with one socket and one permanent endpoint. As the first singleton supplies an endpoint, there are one or two permanent endpoints, and their number has the parity of $w$.

Let $u_i,v_i$ count prefixes satisfying exactly these conditions at cut $i$ with one and two endpoints respectively. We count the cut lists, even if some have no completion. For $i\le M$ use exact counts. For $i>M$ redefine $u_i,v_i$ as upper bounds by
$$
u_i=\sum_{j=1}^{i-2}u_j,\qquad
v_i=\sum_{j=1}^{i-1}u_j+2\sum_{k\ge1,\ i-2k\ge1}v_{i-2k}. \tag{2}
$$

To see this, take a gap $d$ between successive cuts. Staying in the same row closes a block of size $d$. Switching rows closes one of size $w+d$ and requires $d\ge2$. With one endpoint, $w$ is odd, so for each $d\ge2$ one choice keeps the endpoint count and the other adds one. For $d=1$ the only choice adds one. With two endpoints, $w$ is even and only even gaps are allowed, with at most two choices.

Suppose the last cut is $i$ and $t=m-i$. The last two blocks have sizes $t,w+t$. For this prefix the balanced term contributes to $g_{i+t-1}$. The unbalanced term contributes to $g_{i+t/2-1}$ if $t$ is even, and to $h_{i+(t-1)/2}$ if $t$ is odd. The latter requires a prefix with one endpoint. Thus for each fixed coefficient there are at most two choices of term and tail size for $g$ and one for $h$. Set $U_n=\sum_{i\le n}u_i$ and $Z_n=\sum_{i\le n}(u_i+v_i)$. Upper bounds on the coefficients of $f-f_*$ are
$$
Q_f(n)=
\begin{cases}
0 & n\le M,\\
2Z_n & n>M,\ f=g,\\
U_n & n>M,\ f=h.
\end{cases} \tag{3}
$$

## 3. The finite calculation

Here is the algorithm used in [the certificate](checks/laudone.py). A state is the involution of the $w$ sockets pairing those connected by paths, with a fixed point for each socket leading to a permanent endpoint. Accumulate multiplicities of identical states separately at each cut position. Row names are unnecessary after the first cut, since choices are relative to the most recent row.

* At cut 1 start with one fixed point, multiplicity 1.
* For a further cut at distance $d$, staying in the same row appends the reversal on $d$ new sockets to the old involution. Switching rows, allowed for $d\ge2$, places a reversal on all $w+d$ vertices against the old involution on the first $w$. Trace from each of the $d$ new sockets along this reversal and then alternately along the old involution and the reversal. Stop at a new socket or at a fixed point. This gives the new involution, with a fixed point in the second case. Reject if any old vertex went unvisited, since that is precisely a component with no socket. In either operation reject if more than two permanent endpoints would occur.
* At every prefix try finishing with $1\le t\le 2(M+1-i)$. Apply the switching operation at distance $t$, now allowing $t=1$ since we are closing the rows at the boundary. Place the reversal of size $t$ against the resulting involution. Accept exactly if the product is one cycle, by the path criterion of the main proof. The operations just contract paths already traced. Record the contributions above through degree $M$. A terminal singleton, the additional condition for $P$, occurs exactly at $t=1$, and the degree then equals $i$.

Thus no untested tail can affect a coefficient through degree $M$. The final entries $(u_M,v_M,p_M,g_M,h_M)$ are $(19619,294557,2746,326840,11074)$, where $p_M=[x^M]P$.

Take $\beta=87/50$, $T=150$, and write $R_f(n)=[x^n]E(x)f_*(x)$. The certificate verifies these finite inequalities with integer and rational arithmetic.

1. $P_*(1/\beta)>1$. For $0\le n\le T$, the only negative $e_n$ are $e_2=e_3=-1$.
2. For both $f$ and $0\le n\le T$,
   $$
   R_f(n)\ge Q_f(n-2)+Q_f(n-3)+{\bf1}_{n=2}.
   $$
   The inequality is strict at $n\ge2$ for $g$ and at $n\ge4$ for $h$.
3. For $T-M<n\le T$, $R_g(n)\ge(3/5)\beta^n$ and $R_h(n)\ge\beta^n/10$.
4. For $T-3\le n\le T$, the quantities $u_n,v_n,U_n,Z_n$, divided by $\beta^n$, are at most $1/1000,1/5,1/100,1/2$ respectively.

From the repository root run

~~~sh
python3 results/enumerative-combinatorics/r177-laudones-inequality/checks/laudone.py
~~~

## 4. Extending the checks to infinity

For $n>M+2$, both $e_n$ and $R_f(n)$ satisfy the recurrence with nonnegative weights $p_j=[x^j]P$,

$$
s_n=\sum_{j=1}^M p_j s_{n-j}.
$$

Consequently the sign statement for $e_n$ extends to all $n$, and the exponential lower bounds in item 3 persist by item 1.

For $n>T$ subtracting successive instances of (2) gives
$$
u_n=u_{n-1}+u_{n-2},\qquad v_n=3v_{n-2}+u_n.
$$
The four upper bounds of item 4 persist by induction. In order, the needed inequalities are
$$
\beta^{-1}+\beta^{-2}<1,\quad
\frac{3}{5\beta^2}+\frac1{1000}<\frac15,\quad
\frac1{100\beta}+\frac1{1000}<\frac1{100},\quad
\frac1{2\beta}+\frac{201}{1000}<\frac12.
$$
It follows that $Q_g(n-2)+Q_g(n-3)$ is at most $(\beta^{-2}+\beta^{-3})\beta^n<(3/5)\beta^n$, and for $h$ the corresponding bound is smaller by a factor of 100. Hence item 2 persists as well.

Finally the two negative coefficients of $E$ give
$$
[x^n]Ef\ge R_f(n)-Q_f(n-2)-Q_f(n-3).
$$
This proves (1) and strictness throughout the indicated ranges. Finally $A_1,A_3,A_5,A_7=1,1,2,3$ respectively, by the first three terms of $h$ and $P$. The two remaining cases $N=3,5$ give equality.
