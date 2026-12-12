# A limiting density for Wiesner's pair-labelled graphs

**Proposed partial result.** In [Wiesner's question](https://mathoverflow.net/q/499542) the vertices are the two-element subsets of $[n]$. For any distinct anchors $a,b$, the nonedges between the stars $ac$ and $bd$ (with $c,d$ outside $\{a,b\}$) must have matching number less than $m=\lfloor(n-1)/2\rfloor$. Let $f(n)$ be the minimum edge count for $n\ge3$.

Then $f(n)/n^4$ converges to a limit $L$, with
$$
\boxed{0.0692984375=\frac{44351}{640000}\le L\le\frac9{128}=0.0703125.}
$$
This strengthens the lower bound $17/264$ of [Wave 49.4](../../partials/wave-49-4-pair-labelled-graph-edge-bounds/PROOF.md). We use its upper construction and Ravsky's local cover description. The exact constant and the coloring question remain open here.

## 1. Sampling and repair

Take an optimal graph on pairs from $[n]$ and a uniform subset of $k$ labels, $3\le k\le n$. For each anchor pair retain a fixed cover of its nonedges of size at most $m-1$, available by Kőnig's theorem. Conditional on retaining the anchors, the sampled cover size is a sum of $k-2$ entries sampled without replacement from $n-2$ entries in $\{0,1,2\}$, counting the two possible incidences per label. Its expectation is at most $(k-2)/2$ and variance at most $k$ by the sampling variance formula. Hence the expected excess above $\lfloor(k-1)/2\rfloor-1$, truncated at zero, is $O(\sqrt k)$. Remove that many cover members and add every edge from them to the opposite star, at cost at most $k$ per removal. Adding edges never invalidates another cover.

Each original edge on four distinct labels survives with probability at most $(k/n)^4$. Edges on three labels contribute $O(k^3)$ altogether. Taking expectations gives
$$
f(k)/k^4\le f(n)/n^4+O(k^{-1/2})
$$
uniformly in $n\ge k$. Take the lower limit in $n$, then the upper limit in $k$ to obtain convergence.

## 2. Comparing two anchors of the same pair

For each unordered anchor pair enlarge its chosen cover to size exactly $m-1$. Let $X_{ab}(c)$ indicate that $ac$ is **outside** this cover. Write $q_{ab}$ for the fraction covered on the $a$ side, and put $y_{ba}=2(q_{ab}-q_{ba})$. Then
$$
-1\le y_{ba}=-y_{ab}\le1,\qquad
q_{ab}=(1+y_{ba})/4+O(1/n).
$$
Draw labels independently and uniformly, setting $y_{bb}=0$ and invalid $X$ entries to zero. Repeated labels have probability $O(1/n)$, so any bounded quantity may ignore those cases at that cost.

Let $D$ be the probability that four distinct labels $a,b,c,d$ are drawn and $ac,bd$ are adjacent. Conditional on distinct $a,b,c$, if $X_{ab}(c)=1$, adjacency is forced whenever $X_{ba}(d)=1$. The same argument applies with $a,c$ interchanged. Write $Y=y_{ba}, Z=y_{bc}, X=X_{ab}(c), X'=X_{cb}(a)$. Averaging the larger of the two lower bounds gives
$$
\begin{aligned}
D&\ge \tfrac14\mathbb E\max\{(3+Y)X,(3+Z)X'\}-O(1/n)\\
&\ge \frac{9-\mathbb E Y^2}{16}+\tfrac18 M-O(1/n),\\
M&=\mathbb E[|Y-Z|\max(X,X')].
\end{aligned}
$$
Indeed, the two entries of the maximum have equal means, with $\mathbb E[X\mid a,b]=(3-Y)/4+O(1/n)$ for distinct anchors. Their absolute difference dominates $|Y-Z|\max(X,X')$ since $3+Y,3+Z\ge2$.

## 3. Thresholds

For $0<t<1$ orient an edge from $b$ to $a$ when $y_{ba}<-t$. At $b$ write $u,v$ for its out- and indegrees divided by $n$, and $h=\mathbb E_b u=\mathbb E_b v$. Call the two neighbor sets negative and positive, and the rest neutral. Put
$$
Q_b=\mathbb E_{a,c}[1_{Y<-t}(1-X)\mid b].
$$
The distance $|Y-Z|$ is the integral in $t$ of the number of the two neighbor sets separating $a,c$. Negative-neutral and negative-positive pairs contribute with multiplicities one and two. Count both orders, using only $X$ for the negative endpoint and losing at most twice its omissions per order. For positive-neutral pairs use $X$ for the positive endpoint, which omits at most half of all labels up to $O(1/n)$. Thus
$$
M\ge 2\int_0^1\mathbb E_b[u(1-u)+uv+v(1/2-u-v)_+-2Q_b]\,dt-O(1/n).
$$
Here $x_+=\max(x,0)$. By antisymmetry,
$$
\int h\,dt=\tfrac12\mathbb E|Y|,\qquad
\int\mathbb E_b Q_b\,dt=\tfrac18(\mathbb E|Y|-\mathbb E Y^2)+O(1/n).
$$
Define $\Delta=\mathbb E_b[u^2+v^2-v(u+v-1/2)_+]-h$ at each threshold. The first three terms in the preceding bracket have expectation $h/2-\Delta$. Consequently
$$
M\ge\tfrac12\mathbb E Y^2-2\int_0^1\Delta\,dt-O(1/n).
$$

## 4. A degree inequality for oriented graphs

We prove $\Delta\le649/20000$ for every oriented graph, allowing missing edges. First,
$$
\mathbb E(u^2+v^2)-h\le\mathbb E uv.
$$
Indeed sum $u_i+v_j-1$ over arcs $i\to j$ and divide by $n^2$. Each summand is bounded by the fraction of vertices on directed two-step paths from $i$ to $j$. Allowing all endpoint pairs in that path count gives the right-hand side. Also
$$
\mathbb E(u-7/10)_+\le9/200.
$$
If the vertices above this threshold form a fraction $x$, their normalized total outdegree is at most $x(1-x)+x^2/2$. Subtract $7x/10$ and maximize.

By taking one quarter of the original expression for $\Delta$ and three quarters of its path bound, and using $\mathbb E(u-v)=0$, we get
$$
\Delta\le\mathbb E B(u,v)+\frac{19}{100}\frac9{200},
$$
where
$$
B(u,v)=\frac{u^2+v^2-(u+v)/2+3uv}{4}
-v(u+v-1/2)_+-\frac9{200}(u-v)-\frac{19}{100}(u-7/10)_+.
$$
For fixed $v$ this is convex between successive breakpoints in $0\le u\le1-v$. The endpoint checks are below. All decimals in the table are exact. Each row follows by completing the square or checking the ends of the interval.

| $u$ | $v$ range | $B$ | Maximum |
|---|---|---|---|
| $0$ | $[0,.5]$ | $v^2/4-.08v$ | $.0225$ |
| $0$ | $[.5,1]$ | $-.75v^2+.42v$ | $.0225$ |
| $.7$ | $[0,.3]$ | $-.75v^2+.245v+.0035$ | $2821/120000$ |
| $.5-v$ | $[0,.5]$ | $-.25v^2+.215v-.0225$ | $.023725$ |
| $1-v$ | $[0,.3]$ | $-.25v^2+.03v+.023$ | $.0239$ |
| $1-v$ | $[.3,1]$ | $-.25v^2-.16v+.08$ | $.0095$ |

Hence $\Delta\le .0239+.00855=.03245$. Substitution gives $D\ge9/16-.03245/4-O(1/n)$. Each edge with four labels occurs in eight orders, so $f(n)/n^4\ge D/8$, as required.

**Limitation of this estimate.** The hoped-for inequality $\Delta\le0$ fails even for three independent classes of proportions $1/6,1/3,1/2$ with all edges directed from earlier to later classes. Here $\Delta=1/54$. This is an obstruction to that intermediate inequality only. It gives no counterexample to sharpness of the clique construction.
