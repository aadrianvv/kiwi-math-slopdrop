# A uniform power saving for coprime consecutive divisors

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Let $1=d_1<\cdots<d_{\tau(n)}=n$ be the positive divisors of $n$, and put
$$
f(n)=\tau_\perp(n)=\#\{i<\tau(n):\gcd(d_i,d_{i+1})=1\}.
$$
The indices start at $1$. Write $g(k)$ for the maximum of $f(n)$ over squarefree integers with $k$ distinct prime factors.

**Theorem.** Uniformly for all positive integers $n$,
$$
f(n)\ll \tau(n)^{\log_2(234/125)}.
$$
In particular, $g(k)\ll 1.872^k$.

[Erdős and Tenenbaum, *Sur les fonctions arithmétiques liées aux diviseurs consécutifs*, J. Number Theory **31** (1989), 285–311, p. 287, (1.6)](https://www.renyi.hu/~p_erdos/1989-37.pdf#page=3), obtained the exponent $\log_2 3-2/3$ for squarefree $n$ and suggested extending it to arbitrary $n$. This extension is **already known**. [Tenenbaum, *Une inégalité de Hilbert pour les diviseurs*, Indag. Math. **2** (1991), 105–114, Theorem 2](https://tenenb.perso.math.cnrs.fr/PPP/Hilbert.pdf#page=2), proved an all-integer bound $3\tau(n)^{1-c}$ with $c=1/(2+36\log(3/2))$ (natural logarithm) for a broader class defined by regular injections. [De la Bretèche, *Sur une classe de fonctions arithmétiques liées aux diviseurs d’un entier*, Indag. Math. **11** (2000), 437–452](https://doi.org/10.1016/S0019-3577(00)80008-7), established the exponent $\log_2 3-2/3$ for that entire class and its optimality in that generality. Section 1 gives a short reproof of the known bound. The improvement in Sections 2–3 uses disjointness of the original consecutive gaps under a common dilation, not merely the injections. It lowers the squarefree base from $3\cdot 2^{-2/3}=1.88988\ldots$ to $1.872$. The sharp growth of $g(k)$, the remaining extremal question in [Erdős Problem 1100](https://www.erdosproblems.com/1100), is not determined here.

## 1. Three injections: a reproof of the known bound

Let $\mathcal P$ be the set of good pairs $(d,e)=(d_i,d_{i+1})$ counted by $f(n)$. Each of the maps
$$
(d,e)\longmapsto d,\quad (d,e)\longmapsto e,\quad (d,e)\longmapsto de
$$
is injective on $\mathcal P$. The first two assertions are immediate, and the third follows since $d_i d_{i+1}$ strictly increases with $i$. Also $de\mid n$ because the endpoints are coprime. This uses no squarefreeness: at each prime at most one endpoint has positive valuation.

For a positive weight $W(h)=\prod_{p\mid h}t_p$ on the divisors of $n$, one has $W(d)W(e)=W(de)$ on $\mathcal P$. Hölder and the three injections give
$$
\begin{aligned}
f(n)^3&\le
\left(\sum_{h\mid n}W(h)\right)^2
\left(\sum_{h\mid n}W(h)^{-1}\right)\\
&=\prod_{p^a\parallel n}(1+a t_p)^2(1+a/t_p).
\end{aligned}
\tag{1}
$$
Take $t_p=1/(a+1)$. For $a=1$ the local factor is $27/4$. For $a\ge2$ write $z=a+1\ge3$. Then the local factor satisfies
$$
B(z)=(2-1/z)^2(z^2-z+1)\le z^{271/100}.
\tag{2}
$$
Indeed $B(3)=175/9<3^{271/100}$ (equivalently $175^{100}<3^{471}$). Also
$$
\frac{zB'(z)}{B(z)}
=2+\frac{2}{2z-1}+\frac{z-2}{z^2-z+1}
\le2+\frac25+\frac14<\frac{271}{100}
$$
for $z\ge3$, since $z^2-5z+9>0$. Thus $B(z)z^{-271/100}$ decreases. As $271/300<\log_2 3-2/3$, (1) gives
$$
f(n)\le \tau(n)^{\log_2 3-2/3}
$$
for every $n$.

## 2. A weighted interval bound

Assume henceforth $n>1$ and put $N=\tau(n)$, $L=\lceil\log_2 N\rceil$. For $(d,e)\in\mathcal P$ and each $w\mid n/(de)$ draw an edge from $dw$ to $ew$ in the ordered divisor list. Both endpoints divide $n$; $w$ may share prime factors with either endpoint of the original pair. The graph is simple, since $\gcd(dw,ew)=w$ recovers $w$, then division recovers $d,e$.

For each **fixed** $w$ the open intervals $(dw,ew)$ are disjoint, being a common dilation of a subfamily of the original consecutive gaps. In particular at most one such edge crosses any cut between adjacent vertices of the list. We do not assume that $dw,ew$ are consecutive, or that different edges have different first endpoints.

For nonnegative functions $U,V$ on the divisors of $n$ we claim
$$
\sum_{(d,e)\in\mathcal P}\ \sum_{w\mid n/(de)}
U(dw)U(ew)V(w)
\ \le\ L \left(\sum_{h\mid n}U(h)^2\right)
\left(\sum_{h\mid n}V(h)^2\right)^{1/2}.
\tag{3}
$$
Pad the list on the right with dummy zero-weight vertices to length $2^L$ and recursively bisect it into consecutive halves. Charge each edge to the unique node where its endpoints first fall in different halves. For a node with halves $I,J$ the total charge is at most
$$
\left(\sum_{x\in I}U(x)^2\right)^{1/2}
\left(\sum_{y\in J}U(y)^2\right)^{1/2}
\left(\sum_{h\mid n}V(h)^2\right)^{1/2}.
$$
Indeed, Cauchy–Schwarz on the edges charged there gives this by simplicity for the first two factors and by distinctness of the labels $w$ crossing this cut for the last. At a given depth the halves over all nodes are disjoint, so summing by Cauchy–Schwarz bounds that depth by the right side of (3) without $L$. There are $L$ non-leaf depths. This proves (3).

## 3. Multiplicative weights and the improved bound

Take $U,V$ to factor over the prime powers of $n$. For $p^a\parallel n$, denote their local values for exponents $0,\ldots,a$ by $u_i,v_i$ respectively, with $u_0=v_0=1$, $u_i>0$, $v_i\ge0$. If $j=\nu_p(de)$ then the two endpoint exponents are $0,j$ in some order. Thus the inner sum of (3) is a function $F(de)$, a product of the local factors
$$
F_{p,j}=\sum_{i=0}^{a-j}v_i u_i u_{i+j}>0.
$$
In particular $F$ is defined and positive on all divisors. By Hölder, injectivity of the product, and (3),
$$
\begin{aligned}
f(n)^3
&\le \left(\sum_{(d,e)\in\mathcal P} F(de)\right)^2
       \sum_{(d,e)\in\mathcal P} F(de)^{-2}\\
&\le L^2\prod_{p^a\parallel n}
 \left[
   \left(\sum_{i=0}^a u_i^2\right)^2
   \left(\sum_{i=0}^a v_i^2\right)
   \left(\sum_{j=0}^a F_{p,j}^{-2}\right)
 \right].
\end{aligned}
\tag{4}
$$
For $a\ge2$ choose $u_i=(a+1)^{-1/2}$ and $v_i=0$ for every $i\ge1$. Then $F_{p,j}=u_j$ and the bracket equals $B(a+1)$ from (2).

For $a=1$ take $u_1=x=19/25$ and $v_1=y=9/50$. Then $F_{p,0}=1+x^2y$, $F_{p,1}=x$, and the bracket equals
$$
Q=(1+x^2)^2(1+y^2)\left((1+x^2y)^{-2}+x^{-2}\right)
=\frac{1100453559109010969}{167834117719140625}
< (234/125)^3.
$$
Set $\beta=\max\{271/300,(\log_2 Q)/3\}$. Both entries are strictly less than $\log_2(234/125)$, the first by $2^{271}125^{300}<234^{300}$. Every bracket in (4) is at most $(a+1)^{3\beta}$. It follows that
$$
f(n)\le L^{2/3}N^\beta\ll N^{\log_2(234/125)}.
$$
The strict slack absorbs the logarithm; the final estimate is a big-O bound, not a constant-one bound at the displayed exponent. Since $N=2^k$ for squarefree $n$ with $k$ prime factors, this also proves the asserted bound on $g(k)$. $\square$
