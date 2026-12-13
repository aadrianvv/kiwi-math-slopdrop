# An integral drift correction in the presence of triangles

This note gives a weaker substitute for the hereditary drift lemma on arbitrary graphs with triangles. It identifies the remaining quantitative issue. It does not prove doubling for arbitrary graphs.

Use the notation of [the sphere comparison argument](trianglefree.md). For simplicity take a simple graph and a finite hereditary set $Y$. The ambient graph can be infinite. Write $v\to w$ for an outward edge. Put $k(v)=c_Y(v)-p(v)$ for $v\in Y$.

**Lemma.** There is an integral nonnegative flow $a(v,w)$ on the outward edges of $Y$ such that

$$
 b(v)=\frac{k(v)+\sum_{v\to w}a(v,w)-\sum_{u\to v}a(u,v)}{\deg(v)}
$$

is nonincreasing along outward edges in $Y$. Its values belong to the finite set $\{j/m:1\le m\le D,\ |j|\le m\}$. This assertion places no bound on the size of the individual edge flows.

## Construction

Consider all incidences $(v,z)$ with $v\in Y$ and $z\notin Y$ adjacent to $v$. Heredity implies $f(z)-f(v)$ is either zero or one. Mark each incidence with its initial bit $t_0(v,z)=f(z)-f(v)$.

For $v\to w$ in $Y$, draw an arrow from $(v,z)$ to $(w,z')$ if $z'$ can be reached from $z$ by an outward path, allowing a path of length zero. Since $z$ is outside $Y$, the path stays outside $Y$. As long as an arrow carries bit one at its tail and zero at its head, interchange the two bits. Record one unit of flow on $v\to w$ for each such interchange. The integer $\sum_{(v,z)}f(v)t(v,z)$ increases by exactly one at each interchange and is bounded above, so the procedure ends. The final marking $t$ is nondecreasing along every incidence arrow. Counting changes at $v$ gives

$$
 \deg(v)b(v)=k(v)+\sum_{z\notin Y,\ z\sim v}(t_0(v,z)-t(v,z))
            =\deg(v)\Delta f(v)-\sum_{z\notin Y,\ z\sim v}t(v,z).
$$

To compare $b(v),b(w)$ on a fixed edge $v\to w$, let $U$ be the set of all descendants, including themselves, of neighbors $z$ of $v$ outside $Y$ with $t(v,z)=1$. This set is outward closed and disjoint from $Y$. The function $h=f-\mathbf 1_U$ is 1-Lipschitz and rises by one on the given edge. At an exterior neighbor $z$ of $v$, $\mathbf 1_U(z)\ge t(v,z)$. At an exterior neighbor $z'$ of $w$, $\mathbf 1_U(z')\le t(w,z')$ by the incidence-arrow condition. Consequently

$$
 b(v)\ge\Delta h(v)\ge\Delta h(w)\ge b(w).
$$

The middle inequality is exactly nonnegative Ollivier curvature. The formula for $b$ shows the claimed finite range since replacing an exterior increment in $\{0,1\}$ by that increment minus one keeps it between $-1$ and $1$. $\square$

## Quantitative limitation

Let $I(s)$ be the sum of the correction flow entering $Y\cap S_s$. Then

$$
 \sum_{v\in Y\cap S_s}\deg(v)b(v)
   = E_Y(s+1)+I(s+1)-E_Y(s)-I(s).
$$

The uncorrected proof used $E_Y(s)$ comparable to the number of vertices of $Y$ in that layer. The sorting proof only gives $I(s)\le D|Y\cap B(o,s-1)|$ by counting initial bits below the cut. In particular it does not yield a bound by the size of the individual layer. A uniform per-edge bound is [impossible in general](../trees/seam.md), but would suffice by [the bounded-flow criterion](../bounded-flow.md), applied with weights $w_Y(v,w)=1+a(v,w)$. The criterion allows unrelated choices for different hereditary sets.
