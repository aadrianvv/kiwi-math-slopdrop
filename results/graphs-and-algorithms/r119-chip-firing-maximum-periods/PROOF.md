# Large periods from one or two reversed arcs

**Research draft.** David Ji, Michael Li and Daniel Wang, [Periods and Atomic Firing Sequences of Parallel Chip-Firing Games on Directed Graphs](https://arxiv.org/abs/2407.15889v3) ([journal](https://doi.org/10.1007/s00026-025-00760-3)), Conjectures 3.8 and 3.13, predict maximum periods of orders $(n-1)!$ and $a!$ over orientations of $K_n$ and $K_{a,b}$ with $a\le b$, respectively. We propose counterexamples to both, including the balanced case of the second. We also give a short argument for their stabilization Conjecture 5.1. The source already uses the period balance equations and factorial examples. Our change is to start with a circulant orientation and choose defects whose effects can be detected modulo a large integer.

For odd $n=2m+1$ put
$$
N=m^n+(m+1)^n,\qquad D=N/n.
$$
For all sufficiently large such $n$, there are strongly connected orientations on which **every** initial configuration with more than $|E|-|V|$ chips has least eventual period $T$ satisfying

| Graph | Lower bound |
|---|---|
| $K_n$ | $T\ge D/(2n)$ |
| $K_{n,n}$ | $T\ge N^2/n^C$ for some absolute $C$ |

Here $N=\Theta((n/2)^n)$. Stirling's formula shows that even the first lower bound exceeds $n!$ by an exponential factor. The second has $\log T\ge 2n\log(n/2)-O(\log n)$. The final section bounds every period from above. The logarithmic conclusions extend to even sizes by adding vertices to the odd example, directing every new edge incident to an old vertex toward the old vertex and leaving the new vertices empty. Thus the two maxima satisfy
$$
\log\tau(n)=n\log n+O(n),\qquad
\log\tau(n,n)=2n\log n+O(n).
$$

## Period balance

Use the usual parallel rule in the source's Theorems 3.10 and 3.15. A vertex holding at least its outdegree fires once, sending a chip along every outgoing arc. All decisions use the configuration at the start of the round. The state space at fixed chip count is finite. On the eventual cycle record the firing count $f_v$ in one least period. Then
$$
d^+(v)f_v=\sum_{u\to v} f_u,\qquad 0\le f_v\le T.
$$
At the stipulated chip count some vertex fires, and strong connectivity propagates positivity to all vertices. Reversing an arc $u\to v$ changes the column-action balance operator (outgoing minus incoming) by subtracting $(f_u+f_v)(e_u-e_v)$. Thus in the original operator we can insert this vector on the right to describe the modified graph.

## A modular character

Work in $\mathbb Z/D\mathbb Z$. Both $m$ and $m+1$ are units. Put $r=-m/(m+1)$. Then
$$
r^n=1,\qquad J(r)=0,\qquad J(z)=1+z+\cdots+z^{n-1}.
$$
Indeed $J(r)=D/(m+1)^{n-1}$ over the rationals. The identities hold also at $r^{-1}$ and at all powers with exponent coprime to $n$ by permutation of the exponents. In particular no division by $1-r$ modulo $D$ is needed.

## One reversal in a tournament

Index vertices modulo $n$ and orient $i\to i+j$ for $1\le j\le m$. Reverse $0\to1$. Steps of size two still give a directed Hamilton cycle for $m\ge2$. Write $F(x)=\sum_i f_i x^i$ and use $x^n=1$. Then
$$
(m-x-\cdots-x^m)F(x)=(1-x)(f_0+f_1).
$$
Multiplying the first factor on the left by $1-x$ gives $m-(m+1)x+x^{m+1}$. At $x=r^2$ this is $(1-r)(m+(m+1)r)=0$. Consequently $D$ divides $n^2(f_0+f_1)$, since $1-r^2=n/(m+1)^2$.

To save a factor of $n$, use the identity
$$
(1+y)(m-y^2-y^4-\cdots-y^{2m})=m+(m+1)y-J(y)
\quad (y^n=1).
$$
Since $1+r$ is a unit the original factor already vanishes at $x=r^2$, proving $D\mid n(f_0+f_1)$ and the asserted bound.

## Two reversals in a bipartite graph

Use vertices $A_i,B_i$ indexed modulo $n$. Orient $A_i\to B_{i+j}$ for $0\le j<m$, with all remaining arcs pointing back. Reverse $A_0\to B_0$ and $A_0\to B_1$. For $m\ge3$ the arcs $A_i\to B_{i+2}\to A_{i+3}$ survive. Even when $3\mid n$, we also have $B_{i+2}\to A_{i+4}$, so steps three and four give strong connectivity and every $B$ is reached.

Let $F,G$ encode the counts on $A,B$ as before, put $S_j=f_{A_0}+f_{B_j}$ for $j=0,1$, and write $P=1+x+\cdots+x^{m-1}$, $P^*=P(x^{-1})$. The equations are
$$
mF+(P^*-J(x))G=S_0+S_1,\qquad -PF+(m+1)G=-S_0-xS_1.
$$
Use $y=x^m$, so $x=y^{-2}$. At nontrivial complex $n$th roots of unity and at $y=r,r^{-1}$ modulo $D$,
$$
P=-y^2/(1+y),\qquad P^*=-1/(y(1+y)).
$$
Indeed $(1+y)P=J(x)-x^{2m}$, and $1+y$ is a unit at either modular evaluation. Eliminating $F$ gives
$$
d(y)G=\sum_{j=0}^1 (P-my^{-2j})S_j,
\qquad
d(y)=m(m+1)+PP^*
=\frac{(m+(m+1)y)(m+1+my)}{(1+y)^2}.
$$

### A large common divisor

At $r$ and $r^{-1}$ the left side vanishes. The two rows $(P-m,P-my^{-2})$ evaluated there form a matrix with nonzero rational-function determinant in $m$. For example at $m=2$ the determinant over the rationals is $275/108$. Its entries have denominators that are products of powers of $m,m+1$. Multiplication by the adjugate and clearing denominators gives
$$
D\mid h(m) S_j\quad(j=0,1)
$$
for a fixed nonzero integer polynomial $h$. Hence $g=\gcd(S_0,S_1)\ge D/|h(m)|$ for all sufficiently large $m$. This already disproves the balanced conjecture. We will gain a second large factor by showing the ratio $S_0/S_1$ has large height.

### A large reduced ratio

Let angle brackets denote the mean over the $n$ complex roots $y^n=1$. Extracting coefficients gives
$$
S_0-S_1=f_{B_0}-f_{B_1}=\langle(1-y^2)G\rangle=R_0 S_0+R_1 S_1,
$$
where
$$
R_j=\langle L_j(y)\rangle,\qquad
L_j(y)=\frac{(1-y^2)(-y^2/(1+y)-my^{-2j})}{d(y)}.
$$
The trivial character contributes zero on both sides, so the exceptional value of $P$ there is irrelevant.

Over $\mathbb Q(m)$ take the partial fractions
$$
L_j(y)=C_j(y)+\frac{u_j}{y-r}+\frac{v_j}{y-r^{-1}},
$$
where $C_j$ is a Laurent polynomial supported in $[-2,3]$. This follows by clearing the denominator in $d$ and comparing orders at zero and infinity. Since
$$
\left\langle\frac1{y-t}\right\rangle=\frac{t^{n-1}}{1-t^n},
$$
we obtain
$$
R_j=a_j+b_j Z,\quad Z=\frac{(m+1)^n}{N},\quad
a_j=[y^0]C_j-u_j/r,\qquad b_j=u_j/r-v_j r .
$$
Here $r$ is now the rational number $-m/(m+1)$. The coefficients $a_j,b_j$ are rational functions of $m$ independent of the exponent $n$. To check the required nondegeneracy it suffices to specialize at $m=2$. Taking the residues by multiplying by the corresponding linear factor and substituting the pole gives
$$
\begin{array}{c|cc}
j&a_j&b_j\\\hline
0&-7/16&215/1296\\
1&1/16&335/1296
\end{array}
$$
Thus the matrix
$$
M=\begin{pmatrix}1+a_1&b_1\\ 1-a_0&-b_0\end{pmatrix}
$$
has nonzero determinant as a rational function. Clear its denominators by a common scalar to get an integer polynomial matrix $H$.

Now $(S_0,S_1)^t$ is proportional to
$$
w=H(m)\binom{N}{(m+1)^n}
$$
by $(1-R_0)S_0=(1+R_1)S_1$. The input vector is primitive, so $\gcd(w_1,w_2)$ divides $|\det H(m)|$ by applying the adjugate. The same adjugate identity gives $\|w\|_\infty\ge N/n^{O(1)}$ since the entries of the adjugate have polynomial size and the determinant is a nonzero integer for large $m$. Reducing $w$ to primitive form therefore leaves norm at least $N/n^{O(1)}$. This is exactly the norm of $(S_0,S_1)/g$. Combining with the common divisor bound and $S_j\le 2T$ gives the result.

## Stabilization at high chip counts

Conjecture 5.1 in the same paper asks for a common possible period at every sufficiently large chip count. In fact the **set** of possible periods becomes constant on any fixed finite nonempty digraph.

Write $d_i$ and $e_i$ for outdegree and indegree. If a vertex fires every round on a cycle, subtract a fixed number of chips there throughout the cycle until its minimum equals $d_i$. All decisions and the least period are unchanged. Do this at every such vertex. Call the resulting cycle normalized. Its configuration $c(t)$ satisfies $\min_t c_i(t)\le d_i$ for every $i$. We show that its chip total is bounded in terms of the graph alone.

First assume strong connectivity and at least two vertices. Let $(Lh)_i=d_i h_i-\sum_{j\to i}h_j$. There is a strictly positive vector $p$ with $Lp=0$, for instance from stationary probabilities of the simple random walk divided by outdegrees. Normalize $\max_i p_i=1$ and choose $o$ with $p_o=1$. Put $K_i=d_i+e_i$. At each time solve
$$
h_o(t)=0,\qquad (Lh(t))_i=c_i(t)-K_i\quad(i\ne o).
$$
Deleting row and column $o$ gives an invertible matrix with nonnegative inverse. Indeed, if $h_o=0$ and $Lh\ge0$ away from $o$, a negative minimum of $h_i/p_i$ propagates to all in-neighbors by $Lp=0$, eventually reaching $o$. This proves the assertion by applying it also to both signs in the homogeneous problem.

With $q_i(t)\in\{0,1\}$ the firing indicators, $c(t+1)=c(t)-Lq(t)$ and uniqueness give
$$
h(t+1)=h(t)-q(t)+p q_o(t).
$$
Suppose $h_i(t)/p_i$ attains a strictly positive maximum over all times and vertices. Then $i\ne o$, $(Lh(t))_i\ge0$ and hence $c_i(t)\ge K_i$. Since a vertex receives at most $e_i$ new chips in a round, $i$ fired at the preceding time. Thus
$$
h_i(t)/p_i=h_i(t-1)/p_i-1/p_i+q_o(t-1)\le h_i(t-1)/p_i.
$$
The same maximum occurs at the same vertex one step earlier. Iterating around the cycle forces $c_i\ge K_i$ at all times, contrary to normalization. Consequently $h\le0$ everywhere. At a time when $c_o\le d_o$ we have $(Lh)_o\ge0$, so
$$
\sum_i c_i\le d_o+\sum_{i\ne o}K_i-(Lh)_o\le2|E|-e_o.
$$

For a general digraph, on any cycle all arcs between distinct strongly connected components carry zero flow. Sum chip conservation first in source components of the condensation and then proceed in topological order. Firing counts vanish throughout each nonsink component by balance and strong connectivity. Such coordinates are bounded by their thresholds. Sink components are independent, and singleton sinks have constant chip count at most their outdegree after normalization. This bounds the normalized total by $2|E|$ also in the general case. We use the ordinary rule in which outdegree-zero vertices send nothing.

There are now only finitely many normalized cycles. Above their maximum total, a cycle can only arise by adding chips to a normalized cycle with a vertex firing every round. Conversely any such cycle realizes its own least period at every greater total by adding chips at that vertex. Thus the exact set of possible periods stabilizes, as does the minimum over totals at least a given threshold. See the [companion argument](../r159-chip-firing-stabilization/PROOF.md) for the separate prediction following Conjecture 5.1.

Finally every least period is bounded by the number of configurations on $v=|V|$ vertices with at most $2|E|$ chips, namely $\binom{2|E|+v}{v}$. The bound $\binom{M}{v}\le(eM/v)^v$ gives the logarithmic estimates stated at the start.

## Checks and scope

[check.py](check.py) recomputes the specializations in the rational-function argument and tests the balance equations on finite examples. It is supplementary. The proofs use the general identities above. These proposals have no formal verification or external review. A search of arXiv titles and abstracts on parallel chip-firing and the OpenAlex citing works for the journal article found no earlier resolution of these three conjectures. That search cannot establish priority.
