# The exact degree-wise relaxation envelope for Metropolis at a geometric time

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r261.md)

Proposed proof. The review is internal, not peer review or formal verification.

David Aldous's [*Metropolis on Cayley graphs*](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html) (March 2009) asks, in its last item, for a decreasing bound on the relaxation time in terms of the geometric parameter and familiar graph parameters. Alper Ferudun's [9 October 2026 preprint](https://eulersolve.org/papers/amr-096-0008/) gives negative answers to the two preceding questions on monotonicity and comparison for the ordinary relaxation time. [Remark 7.1](https://eulersolve.org/papers/amr-096-0008/paper.pdf?v=c5507e4880c4#page=15) explicitly leaves the decreasing-bound question open. We determine the pointwise best bound in terms of degree and parameter. The bound is decreasing although the relaxation time of an individual graph need not be.

Only the last item is addressed here. It is labelled (ii) a second time on Aldous's page, and (iii) by Ferudun. The bound needs only $p$ and the degree, not the order of the group or an interpretation of the source's $\tau(\infty)$. It is a sharp supremum at these two fixed parameters, not a claim of equality for any one finite graph.

## Theorem

Fix an integer $d\ge2$ and $0<p<1$. Put $q=1-p$ and let
$$
r=\frac{2q}{d+\sqrt{d^2-4(d-1)q^2}},\qquad
\alpha=(d-1)r,\qquad
U_d(p)=\frac{d}{(1-\sqrt{\alpha})^2}.
$$
Thus $r$ is the smaller root of
$$
q(d-1)r^2-dr+q=0,\qquad 0<r<1/(d-1).
$$
For simple random walk on a finite connected simple undirected $d$-regular Cayley graph starting from the identity, let $\mu$ be the law after an independent number $N$ of steps with $\mathbb P(N=k)=p q^k$, $k\ge0$. Use simple random walk as the proposal of a Metropolis chain with target $\mu$. If its eigenvalues in decreasing order are $1=\lambda_1>\lambda_2\ge\cdots\ge\lambda_n$, write
$$
\tau=\frac1{1-\lambda_2},\qquad
\tau_{\rm abs}=\frac1{1-\max_{i\ge2}|\lambda_i|}.
$$
Then, with suprema over all such finite Cayley graphs,
$$
\boxed{\displaystyle
\sup\tau=\sup\tau_{\rm abs}=U_d(p)} .
\tag{1}
$$
In fact the upper bound applies to **any** irreducible reversible proposal on a finite set of at least two states, started at any fixed state, as long as every positive off-diagonal transition probability is at least $1/d$. Thus it also covers simple random walk on all connected graphs of maximum degree at most $d$.

The expression $U_d(p)$ is strictly decreasing in $p$ by the formula for $r$. It tends to $d$ as $p\uparrow1$. As $p\downarrow0$, $U_2(p)\sim4/p$ and for fixed $d\ge3$,
$$
U_d(p)\sim\frac{4(d-2)^2}{d p^2}.
$$
These are statements about the supremum at each $p$, not limits for a fixed finite graph. They follow by expansion or the identity (3) below. The only connected simple graph of degree one is a single edge; its nonconstant Metropolis eigenvalue is $-q$.

## 1. Geometric potential and flux bounds

Let $P$ denote the proposal, $\pi$ its reversible probability and $o$ the start. Write
$$
\mu=p\sum_{k\ge0}q^k\delta_oP^k,\qquad h(x)=\mu(x)/\pi(x)>0.
$$
The potential satisfies
$$
h(x)=\frac{p\mathbf1_{\{x=o\}}}{\pi(o)}+q\sum_y P(x,y)h(y).
\tag{2}
$$
The Metropolis–Hastings chain $M$ accepts a proposed move $x\to y$ with probability $\min(1,h(y)/h(x))$. Its undirected conductances for $x\ne y$ are
$$
c_{xy}=\mu(x)M(x,y)=\pi(x)P(x,y)\min(h(x),h(y)).
$$

On every edge, both ratios of neighboring $h$ values are at least $r$. Indeed, let $a\le1$ be the minimum ordered ratio, attained with $h(y)/h(x)=a$. At $y$ the proposal gives $x$ probability at least $1/d$, and every other neighbor, including $y$ itself if applicable, has value at least $a h(y)$. By (2),
$$
1/q\ge 1/(da)+(1-1/d)a .
$$
This implies $a\ge r$.

Direct each unequal edge from higher $h$ to lower $h$ and on $x\to y$ put
$$
J_{xy}=q\,\pi(x)P(x,y)(h(x)-h(y)),\qquad
B=q(1/r-1).
$$
Edges with equal values carry zero flux. The ratio bound gives $0\le J_{xy}\le B c_{xy}$. The root equation for $r$ implies
$$
B(1-\alpha)=dp.
\tag{3}
$$
Denote total incoming and outgoing flux at $x$ by $I_x$ and $O_x$. By (2) and reversibility,
$$
I_x-O_x=p(\mu(x)-\mathbf1_{\{x=o\}}).
\tag{4}
$$
At each $x\ne o$ there must be at least one incoming edge, consuming at least $1/d$ of the proposal probability out of $x$. Every downhill neighbor has value at least $r h(x)$. Consequently
$$
O_x\le q\mu(x)(1-1/d)(1-r)
    =\frac{\alpha B}{d}\mu(x)\qquad(x\ne o).
\tag{5}
$$
Finally the holding probability satisfies
$$
\mu(x)M(x,x)=\mu(x)P(x,x)+O_x/q
\tag{6}
$$
by summing the rejected proposals.

## 2. Both spectral bounds

Set $v=\sqrt{\alpha}$ and $g=(1-v)^2/d$. For either sign, use $2|ab|\le a^2/v+v b^2$ on the oriented edges. Since a square is nonnegative,
$$
\begin{aligned}
\sum_{\{x,y\}}c_{xy}(f(y)\pm f(x))^2
 &\ge\frac1B\sum_{x\to y}J_{xy}(f(y)\pm f(x))^2\\
 &\ge\frac1B\sum_x\big((1-v)I_x+(1-1/v)O_x\big)f(x)^2 .
\end{aligned}
\tag{7}
$$
The first sum counts each nonloop edge once. At $x\ne o$, (4) and (5) bound the coefficient of $f(x)^2$ from below by
$$
\left(\frac{(1-v)p}{B}
       -\frac{(1-v)^2}{v}\frac{\alpha}{d}\right)\mu(x)
  =g\mu(x)
$$
using (3). For the minus sign subtract the constant $f(o)$ before applying (7). This gives
$$
\langle f,(I-M)f\rangle_\mu
 \ge g\sum_x\mu(x)(f(x)-f(o))^2
 \ge g\operatorname{Var}_\mu f .
$$

For the plus sign the full form $\langle f,(I+M)f\rangle_\mu$ is the plus edge sum in (7) **plus** $2\sum_x\mu(x)M(x,x)f(x)^2$. In particular the coefficient at the root, using (6) and dropping its nonnegative incoming contribution, is at least
$$
2\mu(o)P(o,o)+\frac{O_o}{q}
   \left(2-\frac{q}{B}(1/v-1)\right).
$$
Here
$$
\frac{q}{B}(1/v-1)
 \le\frac{r}{1-r}(1/\sqrt r-1)
 =\frac{\sqrt r}{1+\sqrt r}<1
$$
since $v\ge\sqrt r$. Moreover (4) gives $O_o\ge p(1-\mu(o))$ and $\mu=p\delta_o+q\mu P$ gives $1-\mu(o)\ge q\mu(o)(1-P(o,o))$. Thus the root coefficient is at least $p\mu(o)\ge g\mu(o)$: indeed
$$
g/p=\frac{1-v}{B(1+v)}\le1,\qquad
B=\frac{d(1-r)}{1+(d-1)r^2}\ge1-r\ge1-v .
$$
So $\langle f,(I+M)f\rangle_\mu\ge g\|f\|_{2,\mu}^2$. Both relaxation times are at most $1/g$.

## 3. Sharpness using finite Cayley graphs

First perform a test calculation on the infinite $d$-regular tree, rooted at $o$; for $d=2$ this is the two-sided line. The geometric-time law at a vertex of distance $j$ has mass $a_0 r^j$, where $a_0=p/(1-qr)$. Indeed this is summable as $\alpha<1$, satisfies the equation $\mu=p\delta_o+q\mu P$ at the root and everywhere else by the equation for $r$, and is unique among summable solutions by contraction in total variation. The total mass of sphere $j\ge1$ is therefore $a\alpha^j$ with $a=a_0 d/(d-1)$. The total Metropolis conductance from sphere $j$ to its parent sphere is $a\alpha^j/d$.

For $L\ge1$ take a radial function $f_L$ equal to $\alpha^{-j/2}$ at distances $1\le j\le L$ and zero otherwise. Its second moment is $aL$ and its first moment is bounded in $L$ for fixed $d,p$. Its Dirichlet form is
$$
\frac{a}{d}\big(1+(L-1)(1-\sqrt\alpha)^2+\alpha\big).
$$
Thus the ratio of Dirichlet form to variance tends to $g$.

Here is an explicit finite Cayley approximation. Use the rooted tree of reduced words on $d$ involutive generators, where consecutive letters cannot agree and edge color $i$ appends or cancels letter $i$. On the finite set of words of length at most $H$, define a permutation for each color by swapping endpoints of all retained edges of that color and fixing unmatched vertices. These permutations are distinct nonidentity involutions. Take the finite group they generate with these $d$ generators and its undirected Cayley graph, using right actions in word order. Distinct reduced words of length at most $H$ induce distinct group elements since they send the empty word to distinct vertices of the truncated tree. Hence walks of length at most $H$ from the identity follow precisely the tree word reduction. At each fixed distance the finite geometric-time masses converge to the tree masses as $H\to\infty$, since the tail probability for longer walks is $q^{H+1}$.

For fixed $L$ the radial test depends, for its variance and Dirichlet form, only on the ball through distance $L+1$. Its edges incident to the support are the tree edges once $H>L+1$, and their Metropolis conductances converge by the mass convergence. The finite-graph Rayleigh quotients therefore tend to the tree test quotient. Taking $H\to\infty$ first and then $L\to\infty$ shows that the infimum of the finite right spectral gaps is at most $g$. Since $\tau\le\tau_{\rm abs}$, this proves both equalities in (1).

## December 15 companion

[Finite Size](FINITE-SIZE.md)

Uniform ordinary relaxation order 1+min{p^−2,log²(1+np)} for reversible proposals with bounded support degrees, uniformly positive positive-edge probabilities, a uniform lazy right gap, and stationary weights comparable to 1/n. Includes bipartite expanders, not absolute relaxation or sharp finite-size constants. Add FINITE-SIZE.md beside R261 PROOF.md and leave the ranked lead intact. The newer research PROOF.md duplicates its sharp envelope, including the general reversible-proposal upper bound; do not import that file or create a row. Same-folder links to PROOF.md resolve to R261 (its α is companion b).
