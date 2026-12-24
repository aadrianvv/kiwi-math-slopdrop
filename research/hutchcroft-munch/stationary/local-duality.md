# Local drift, edge expansion and doubling at a fixed center

Let $G$ be a connected graph of maximum degree $D\ge2$, with at least two vertices. Let $P$ denote its half-lazy simple random walk, $d$ the graph distance, and $\pi(x)=\deg(x)$ its reversible measure. Assume that $W_1(P_x,P_y)\le1$ on every edge. The argument allows loops and parallel edges with their usual multiplicities.

Fix a root $o$. For $r\ge0$ define
$$
\begin{aligned}
 a_t(o)&=\mathbb E_o d(o,X_t),\\
 h_o(r)&=\min_{\varnothing\ne A\subseteq B(o,r)}
         \frac{|\partial_E A|}{\pi(A)},\\
 \lambda_o(r)&=\max_{\operatorname{Lip}(u)\le1}
             \min_{z\in B(o,r)}(P-I)u(z),\\
 K_o(r)&=\frac{\pi(B(o,2r))}{\pi(B(o,r))}.
\end{aligned}
$$
The edge boundary includes every edge leaving $A$. All distances to the root are integer-valued, and balls are closed. The constant function shows $\lambda_o(r)\ge0$.

**Proposition.** For every integer $R\ge1$,
$$
 R\lambda_o(2R)\le\frac R2 h_o(2R)
 \le \log K_o(R)
 \le \log 4+8192 D R\lambda_o(R/16). \tag{1}
$$
Also, for all integers $t\ge1$ and real $r\ge0$,
$$
 a_t(o)\le2r+t\lambda_o(r). \tag{2}
$$
In particular all estimates here compare quantities at the same root. The upper bound in (1) does not assume displacement estimates at the other starting vertices.

## Drift as a finite linear program

One may impose $u(o)=0$ and use only values on $B(o,r+1)$ with all pairwise Lipschitz constraints in the ambient distance. The feasible set is compact and every such function extends to the entire graph, for example by taking the minimum over $u(v)+d(v,\cdot)$ for the specified vertices $v$. By finite minimax and Kantorovich duality,
$$
 \lambda_o(r)
 =\min_{\mu\text{ a probability on }B(o,r)}
       W_1(\mu,\mu P).
$$
Indeed, the minimum over $z$ in the definition equals the minimum over probabilities of the average drift. Interchanging maximum and minimum gives the dual transport formula. This identity is optional for the estimates.

If $u$ is 1-Lipschitz, edge reversal gives
$$
 \sum_{z\in A}\pi(z)(P-I)u(z)
 =\frac12\sum_{\substack{z\in A,\ w\notin A\\z\sim w}}
           (u(w)-u(z))
 \le\frac12 |\partial_E A|.
$$
This proves $\lambda_o(r)\le h_o(r)/2$. For $R\le j<2R$, each outside vertex in the next layer has enough degree to account for every crossing edge ending there. Therefore
$$
 \pi(B(o,j+1))\ge (1+h_o(2R))\pi(B(o,j)).
$$
Multiply these inequalities and use $\log(1+s)\ge s/2$ for $0\le s\le1$ to obtain the first two comparisons of (1).

To see (2), put $f=d(o,\cdot)$ and $u=t^{-1}\sum_{i=0}^{t-1} P^i f$. The curvature assumption makes $P$ preserve 1-Lipschitz functions by coupling along edges and summing along shortest paths. Thus $u$ and $P^t f$ are 1-Lipschitz. For $z\in B(o,r)$ this gives
$$
 (P-I)u(z)=\frac{P^t f(z)-f(z)}t
      \ge\frac{a_t(o)-2r}t.
$$
Now use the definition of $\lambda_o(r)$.

## A controlled coupling

We record a fixed-time implication separately. For any integer $t\ge16R$,
$$
 a_t(o)\le R/4\quad\Longrightarrow\quad
 K_o(R)\le 4\exp(512DR^2/t). \tag{3}
$$
The proof uses a coupling with a changed transition law, as in [Zhou's log-Harnack method](https://arxiv.org/abs/2607.27162). We need only a second-moment bound on the density.

Start $X$ at $o$ and $Y$ at $y\in B(o,2R)$. Set $\delta=16R/t\le1$. Until the walks meet, choose the next step as follows.

* With probability $1-\delta$, couple the natural transitions so that their expected new distance is at most the present one. This follows by the triangle inequality for $W_1$ along a shortest path.
* With probability $\delta$, let $X$ make a natural step and let $Y$ move one step toward the present position of $X$ along a shortest path.

After meeting use identical natural moves. In the second case the expected distance falls by at least $1/2$, since $X$ moves by at most one with probability at most $1/2$. Consequently, for the first meeting time $\tau$,
$$
 (\delta/2)\mathbb E(\tau\wedge t)\le d(o,y)\le2R,
 \qquad \mathbb P(\tau>t)\le1/4.
$$
The first walk has the natural law. Markov's inequality and $a_t(o)\le R/4$ give $\mathbb P(X_t\in B(o,R))\ge3/4$, so under this coupling $\mathbb P(Y_t\in B(o,R))\ge1/2$.

Conditional on its own past ending at $v$, the next-step law of $Y$ has the form $(1-\delta)P_v+\delta\nu$, with $\nu$ a probability supported on the support of $P_v$. This holds after mixing over the unseen past of $X$ and includes the case of already having met, by taking $\nu=P_v$ on that event. Since each positive $P(v,w)$ is at least $1/(2D)$, the conditional squared density under the natural transition has expectation
$$
 \sum_{w:P(v,w)>0}\frac{((1-\delta)P(v,w)+\delta\nu(w))^2}{P(v,w)}
 =1+\delta^2\left(\sum_{w:P(v,w)>0}\frac{\nu(w)^2}{P(v,w)}-1\right)
 \le1+2D\delta^2.
$$
Multiplying conditional densities and iterating expectations shows that the path density of the controlled $Y$ relative to the natural walk from $y$ has second moment at most $\exp(2D\delta^2t)$. Cauchy–Schwarz applied to the event of ending in $B(o,R)$ gives
$$
 P^t(y,B(o,R))\ge\tfrac14\exp(-2D\delta^2 t).
$$
Sum over $y\in B(o,2R)$ with weights $\pi(y)$. The weighted sum is at most $\pi(B(o,R))$ by reversibility, proving (3).

## Completion and consequences

Set $\lambda=\lambda_o(R/16)$. If $0<\lambda\le1/128$, choose $t=\lfloor R/(8\lambda)\rfloor$. Then $t\ge16R$ and $t\ge R/(16\lambda)$. Equation (2) gives $a_t(o)\le R/4$. Equation (3) proves the upper bound in (1). When $\lambda=0$ let $t$ tend to infinity in (3) using (2). For $\lambda>1/128$ use the elementary bound $K_o(R)\le D(D+1)^{2R}$, obtained by permitting a hold at each step of any path from $o$. This also implies the stated upper bound.

Thus the following uniform estimates over any chosen family of graphs and roots of bounded degree are equivalent.

* $h_o(R)=O(1/R)$.
* $\lambda_o(R)=O(1/R)$.
* $K_o(R)=O(1)$.
* $a_t(o)=O(\sqrt t)$.
* $\mathbb E_o d(o,X_t)^2=O(t)$.

For the first three use (1), monotonicity of $h_o,\lambda_o$ in the radius, and bounded degree at small scales. Equation (2) with $r=\lceil\sqrt t\rceil$ gives the mean bound. The conditional variance estimate for the 1-Lipschitz Doob martingale in [Local exceptions](../local.md) gives the second moment. Conversely, from $a_t(o)\le C\sqrt t$ with $C\ge1$ take $t=\lfloor R^2/(16 C^2)\rfloor$ in (3) for all sufficiently large $R$. The degree bound handles smaller $R$. None of these implications proves that the five estimates hold in the entire curvature class.
