# A positive mixed second variation at two cubes

This is a companion to the [tensor-volume note](slicing-tensor-local.md), still not a proof of its global conjecture. For each of the two dimensions $n,m\ge2$ choose a fixed list of continuous piecewise-affine convex functions $g_i$ on $Q_{n-1}$, $1\le i\le n$, and $h_j$ on $Q_{m-1}$, $1\le j\le m$, all nonnegative and vanishing at zero. Write $g_i(x)=\max_{(c,s)}(c+s\cdot x)$ with finitely many distinct pieces including $(0,0)$ and $c\le0$, and similarly $h_j(y)=\max_{(d,r)}(d+r\cdot y)$. For small positive $t,u$ set
$$
 K_t=\{x:\ \sigma x_i+t g_i(\sigma x_{\hat i})\le1,\ i\le n,\ \sigma=\pm1\},\qquad
 L_u=\{y:\ \sigma y_j+u h_j(\sigma y_{\hat j})\le1,\ j\le m,\ \sigma=\pm1\},
$$
where functions are extended by their displayed maxima. Both bodies are symmetric, are contained in the respective cubes by the zero pieces, and contain all coordinate unit vectors for small parameters.

All expectations below use independent uniforms on the indicated cubes unless specified. Put
$$
 G_i=E g_i,\qquad C_i=E(g_i-x\cdot\nabla g_i),\qquad H_j=E h_j,\qquad D_j=E(h_j-y\cdot\nabla h_j).
$$
For $\ell\ne i$ let $\bar g_{i,\ell}(v)$ be the expectation of $g_i$ conditioned on $|x_\ell|=v$ with the two signs equally weighted, $0\le v\le1$; use $\bar h_{k,j}$ analogously. With $V$ uniform on $[0,1]$ one has, in the notation of that note,
$$
\begin{aligned}
 \lim_{t,u\downarrow0}\frac{\log R(K_t,L_u)}{tu}
  ={}&\sum_{i,j}(G_i-C_i)(H_j-D_j)\\
    &+\sum_{i\ne\ell,\ j\ne k}
        \operatorname{Cov}(\bar g_{i,\ell}(V),\bar h_{k,j}(V))
   \ \ge\ \left(\sum_i G_i\right)\left(\sum_j H_j\right).
\end{aligned}                                                        \tag{1}
$$
In particular there is strict supermultiplicativity along any such two fixed nontrivial perturbations at all sufficiently small $t,u>0$, without a ratio condition. This does not give a common neighborhood over moving lists or over arbitrary corner-spike shapes. The inequality follows from $C_i,D_j\le0$ and monotonicity of each evenized convex conditional average on $[0,1]$.

## 1. The mixed expansion inside the matrix cube

Let $X$ have independent uniform entries on $[-1,1]$, with $m$ rows and $n$ columns. Set $p=(j,i)$ for a cell. In its row and column outside that cell write $x=X_{j,\hat i}, y=X_{\hat j,i}$; let $Z=X_{\hat j,\hat i}$. The polar generators of $K_t$ are $\pm(e_i+t s)/(1-tc)$ with $s$ placed in its $n-1$ slots, and similarly for $L_u$. Thus the constraints of the tensor body inside the matrix cube are $\sigma X_{ji}\le1-b_p^\sigma$, where
$$
 b_p^\sigma=\max_{(c,s),(d,r)}
 \{t(c+\sigma s\cdot x)+u(d+\sigma r\cdot y)+tu(\sigma r^\top Zs-cd)\}.
$$
Each threshold is independent of its own cell, bounded by $O(t+u)$, has Lipschitz constant $O(t+u)$, and lies between $\max(t g_i(\sigma x),u h_j(\sigma y))$ and $t g_i(\sigma x)+u h_j(\sigma y)+O(tu)$. In fact it differs from the latter sum without error term by $O(tu)$ in either direction. For a.e. $x,y$ both individual maximizing pieces are unique. They simultaneously maximize the full expression once both parameters are sufficiently small, since each leading loss is proportional to $t$ or $u$ at that fixed point, yet all interactions are $O(tu)$. Hence by bounded convergence and independence of the centered block $Z$,
$$
 E b_p^\sigma=tG_i+uH_j-tu C_iD_j+o(tu).                           \tag{2}
$$

Let $A_p(t,u)$ denote the violation at cell $p$ in either sign. Conditional on the other entries its probability is $(b_p^++b_p^-)/2$. For any function of $(t,u)$ write $\Delta f=f(t,u)-f(t,0)-f(0,u)+f(0,0)$. For distinct cells $p=(j,i)$ and $q=(k,\ell)$ set
$$
 B_{p,q}=E_{\partial p,\partial q}\big[g_i(\sigma_p X_{j,\hat i})\,h_k(\sigma_q X_{\hat k,\ell})\big],
$$
where the two cells are replaced by independent uniform signs $\sigma_p,\sigma_q$ and all other entries are ordinary uniform. Then
$$
 \Delta\Pr(A_p\cap A_q)=tu(B_{p,q}+B_{q,p})+o(tu).               \tag{3}
$$
For comparable $t,u$ this follows by freezing both thresholds at the respective signs of the other cell: each threshold changes by $O((t+u)^2)$ on its possible intersection box and the other cell's width is $O(t+u)$, hence the probability error is $O((t+u)^3)$. We may drop the mixed $O(tu)$ term from each threshold in the product at the same accuracy. This gives (3) after differencing. The same computation handles either one-parameter intersection separately.

For clarity about arbitrary rates, suppose $u=o(t)$. The event $A_p(t,u)$ contains $A_p(t,0)$ by the zero pieces; denote the difference by $J_p$. Its thickness on each side is $u h_j(\sigma x')+O(tu)$, with $x'=X_{\hat j,i}$, and it lies within $O(t)$ of that side. In $J_p\cap A_q(t,0)$ replace the latter threshold by the one with the $p$-entry frozen at the corresponding sign. The change in it is $O(t^2)$ and the probability error is $O(ut^2)$: for each choice of signs and all remaining entries the resulting $q$-strip has length $O(t^2)$ independently of the $p$-entry, and for each $q$ the $p$-strip has length $O(u)$. Now integrate $J_p$ conditionally and freeze its leading thickness coefficient at the sign of the $q$-entry with error $O(ut^2)$ in probability. This gives $tu B_{q,p}+o(tu)$, and conversely for $A_p(t,0)\cap J_q$. Also $\Pr(J_p\cap J_q)=O(u^2)$: at fixed signs and remaining entries the two strips are of width $O(u)$ around graphs of slope $O(t)$ in the other cell. Two points of their intersection have differences bounded in each coordinate by $O(u)+O(t)$ times the other difference (that is, $|\Delta x|\le C u+C t|\Delta y|$, and the converse), so the intersection has diameter $O(u)$. Finally the $u$-only intersection is $O(u^2)$. This proves (3) here; symmetry and subsequences cover all rates.

Any intersection involving $r\ge3$ distinct cells has mixed difference $o(tu)$. For $u\le t$ the part added to the $t$-only intersection lies in a union over one changing cell $J_p$ of thickness $O(u)$ with all other involved cells within $O(t)$ of a sign, hence contributes $O(ut^{r-1})$. The $u$-only intersection costs $O(u^r)$. The reverse case is symmetric.

## 2. Cancellation of common rows and columns

Let $S(t,u)=\Pr(X\in T(K_t,L_u))$. Inclusion–exclusion with (2)–(3) gives
$$
 \Delta S=tu\left(\sum_{i,j} C_iD_j+\sum_{p\ne q}B_{p,q}\right)+o(tu),
$$
the cell-pair sum being ordered. Since $S(t,0)=1-tm\sum G_i+O(t^2)$ and $S(0,u)=1-un\sum H_j+O(u^2)$, and $R=S/(S(t,0)S(0,u))$, the mixed log ratio coefficient is
$$
 \sum_{i,j} (C_iD_j-G_iH_j)
       +\sum_{p\ne q}(B_{p,q}-G_i H_k).
$$
For distinct rows and columns, the sole common entry in $B_{p,q}$ is $X_{j,\ell}$. Conditioning on its magnitude and averaging the two independent signs of the marked cells gives exactly the covariance in (1). For $j=k$ and $i\ne\ell$ one has $B_{p,q}=\bar g_{i,\ell}(1)H_j$, and for $i=\ell$, $j\ne k$ the dual formula is $G_i \bar h_{k,j}(1)$. Now
$$
 \sum_{\ell\ne i}\big[\bar g_{i,\ell}(1)-G_i\big]
        =E\,x\cdot\nabla g_i=G_i-C_i
$$
by integration by parts on the cube, and similarly for $h$. Adding these same-row and same-column terms to the same-cell difference gives exactly $(G_i-C_i)(H_j-D_j)$ per $i,j$, proving (1).

