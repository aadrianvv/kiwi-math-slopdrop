# A scale-invariant Poincaré inequality from pointwise diffusion

The following argument applies to any graph in the setting of [the main proof](../pointwise-diffusion.md) once uniform volume doubling and pointwise diffusion hold, including graphs with triangles if those two bounds come from another argument. It uses a coupling with a prescribed jump as in [Zhou, Lemma 5.3](https://arxiv.org/abs/2607.27162). Related heat-kernel localization and dilation reduction appear in [Guo, Huang and Huang, Sections 6–7](https://arxiv.org/abs/2607.15522) for Bakry–Émery curvature.

Let $G$ have maximum degree $D\ge2$ and no isolated vertices. Write $Q$ for the simple walk, $P=(I+Q)/2$, and $\pi(x)=\deg(x)$. Suppose $P$ has nonnegative Ollivier–Ricci curvature, $\pi$ doubles with constant $K$, and $\mathbb E_x d(x,X_n)^2\le Cn$ for $X$ with kernel $P$. Enlarge $C$ to at least one. All balls below are closed. For $S\subseteq V$ and a function $u$ write

$$
 \mathcal E_S(u)=\sum_{\{v,w\}\in E,\ v,w\in S}(u(v)-u(w))^2,
 \qquad
 u_S=\frac{\sum_{v\in S}\pi(v)u(v)}{\pi(S)}
$$

where the mean is used only for finite nonempty $S$, and edges in the energy are counted with multiplicity. For all integer $R\ge1$ and $B=B(o,R)$ we claim

$$
 \sum_{v\in B}\pi(v)(u(v)-u_B)^2
 \le C'(D,C,K)R^2 \mathcal E_{B(o,2R)}(u).
$$

## 1. An overlap estimate

Use the more lazy walk with kernel $J=(I+P)/2$. Its pointwise second moment is at most $Cn$ by conditioning on the binomial number of $P$-steps. For $x\ne y$, let $r=d(x,y)$ and choose a parent $y^-$ of $y$ toward $x$. By the curvature hypothesis, the triangle inequality for $W_1$ and mixing with the identity, the rows $J(x,\cdot),J(y,\cdot)$ admit a coupling of mean distance at most $r$. We may force the entire column $y^-$ to be paired with $x$. Indeed, the atom $(x,y)$ has mass at least $1/2$ by the two holding probabilities. Swap equal amounts of $(w,y^-),(x,y)$ into $(x,y^-),(w,y)$ for $w\ne x$ until the column is exhausted. This uses at most $1/4$ of the atom and never raises the mean distance because $d(w,y)\le d(w,y^-)+1$.

Couple two $J$-walks by these one-step couplings, moving them together after they coincide. Their distance $Z_j$ is a nonnegative supermartingale with jumps of magnitude at most two and conditional second moment of the increment at least $1/(4D)$ while positive. Set

$$
 L=32R,\qquad n=16384 D R^2.
$$

Start the walks at any two vertices in $B$. Stop at the first time $\sigma$ when $Z_j=0$ or $Z_j\ge L$. Until stopping, the conditional drift of $h(Z_j)$ for $h(z)=z(2L+4-z)$ is at most $-1/(4D)$, by the quadratic identity and nonpositive drift of $Z_j$. Since $h\ge0$ on $[0,L+2]$, summing gives $\mathbb E(\sigma\wedge n)\le 4D h(Z_0)$. Also the probability of hitting $L$ or above by time $n$ before hitting zero is at most $Z_0/L$ by stopping $Z_j$. As $Z_0\le 2R$, the probability of not yet meeting at time $n$ is at most

$$
 \frac{2R}{L}+\frac{4D(2R)(2L+4)}{n}<\frac18.
$$

Thus any two such $n$-step laws differ in total variation by at most $1/8$.

## 2. Reflection and energy

Choose an integer $M>1$ sufficiently large that $4Cn/((M-1)R)^2\le 1/32$. This depends only on $D,C$. Let $U=B(o,MR)$ and let $J_U$ replace each possible step out of $U$ by holding at the departure vertex. The measure $\pi$ restricted to $U$ is reversible for $J_U$.

For a $J$-walk started at $x\in B$, put $a=(M-1)R$. If its first exit from $U$ occurs by time $n$, then at that exit it is farther than $a$ from $x$. By the strong Markov property and the uniform moment bound, the conditional probability of ending within distance $a/2$ of the exit location is at least $1-4Cn/a^2$. Its final distance from $x$ is then at least $a/2$. Consequently the exit probability by time $n$ is at most

$$
 \frac{4Cn/a^2}{1-4Cn/a^2}\le\frac1{31}.
$$

Coupling the reflected and original chains until the first attempted exit now shows that the total variation distance of $J_U^n(x,\cdot)$ and $J_U^n(y,\cdot)$ is less than $1/2$ for all $x,y\in B$.

The pointwise minimum of these two rows has mass at least $1/2$. Integrating
$(u(x)-u(y))^2\le2(u(x)-u(z))^2+2(u(y)-u(z))^2$
against that minimum gives

$$
 (u(x)-u(y))^2\le4(A_x+A_y),
 \qquad A_x=\sum_{z\in U}J_U^n(x,z)(u(x)-u(z))^2.
$$

Average over $x,y\in B$ with weights $\pi(x)\pi(y)/(2\pi(B))$. Reversibility and the spectral inequality $1-\lambda^n\le n(1-\lambda)$ for $\lambda\in[-1,1]$ imply

$$
\begin{aligned}
 \sum_B\pi(u-u_B)^2
 &\le4\sum_U\pi(x)A_x
 =8\langle u,(I-J_U^n)u\rangle_{\pi|_U}\\
 &\le8n\langle u,(I-J_U)u\rangle_{\pi|_U}
 =2n\mathcal E_U(u).
\end{aligned}
$$

This proves the claim with $M$ in place of two.

## 3. Reduction to dilation two

Suppose first $R\ge8M$. Set $s=\lfloor R/(4M)\rfloor$, so $R/(8M)\le s\le R/(4M)$. Take a maximal subset of centers $z_i\in B$ at pairwise distances greater than $s$, including $z_1=o$. Then $B_i=B(z_i,s)$ cover $B$. The balls $B(z_i,s/2)$ are disjoint and lie in $B(o,2R)$. Each has measure at least $K^{-\lceil\log_2(32M)\rceil}\pi(B)$ because $B\subseteq B(z_i,2R)$. Thus the number of centers and every ratio $\pi(B)/\pi(B_i)$ are bounded solely in terms of $M,K$.

Join two centers if their distance is at most $2s+1$. The resulting graph is connected, since every path in $B$ gives a walk through the centers by assigning each path vertex to a covering ball and assigning each center to itself. For adjacent centers, both $B_i,B_j$ are contained in $W=B(z_i,4s)$. The preceding estimate for $W$ uses energy in $B(z_i,4Ms)\subseteq B(o,2R)$. By Jensen,

$$
 |u_{B_i}-u_{B_j}|^2
 \le 2\left(\frac1{\pi(B_i)}+\frac1{\pi(B_j)}\right)
     \sum_W \pi(u-u_W)^2
 \le C_1\frac{R^2}{\pi(B)}\mathcal E_{B(o,2R)}(u).
$$

Following a simple path to $z_1$ and using the bounded number of centers gives the same estimate, with an enlarged constant, for $|u_{B_i}-u_{B_1}|^2$. Finally,

$$
 \sum_B\pi(u-u_B)^2
 \le\sum_B\pi(u-u_{B_1})^2
 \le 2\sum_i\left(
  \sum_{B_i}\pi(u-u_{B_i})^2+
  \pi(B_i)|u_{B_i}-u_{B_1}|^2\right).
$$

Apply the estimate from Section 2 to each $B_i$ and use $\pi(B_i)\le K\pi(B)$ to finish. For $R<8M$, the size of $B$ is bounded in terms of $D,M$ and $(u(v)-u(o))^2\le R\mathcal E_B(u)$ along a shortest path. This covers the remaining radii. $\square$
