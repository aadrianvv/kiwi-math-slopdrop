# A finite proof of the fixed-deficit lower bound

The [Lean theorems](../../../../formalization/KiwiLean/P7a.lean) cover both asymptotics in [P7a](../../p7a-linear-deficit.md). Here is the change to §3. It avoids passing to convergent subsequences of the rectangle sizes.

Write $k=\lfloor 1/q\rfloor$, $j=k+1$. Suppose the booksize is bounded by
$$
 b=qn/2-L\sqrt n-H
$$
for a sufficiently large constant $H$. Use the [bipartite core](../../../../formalization/KiwiLean/P7a/Core.lean) from §2. Write $X,Y$ for its parts with $|X|\ge |Y|$, $S$ for the exceptional set, $s=|S|$, $\Delta=(|X|-|Y|)/2$ and $M$ for the number of missing pairs. We have $s\le 100c$, $M+\Delta^2=O_c(n)$.

## Choose a cutoff once

Choose a small $\varepsilon>0$ depending only on $c,q$. Then choose $D$ so $M\le D\varepsilon n$. [Retain](../../../../formalization/KiwiLean/P7a/Retention.lean) precisely the rectangles with both sides larger than $D$. By (5) their sides are at most $b+\varepsilon n$. Each retained vertex has degree at most $2b+2D+s$. Indeed, if both sides exceed $\varepsilon n$, (5) bounds both by $b+D$. Otherwise their sum is at most $b+2\varepsilon n\le 2b$.

With $r$ retained vertices the [edge budget](../../../../formalization/KiwiLean/P7a/Deficit.lean) therefore implies $r(1/2-q)<c$ and, for $r>0$,
$$
 M+\Delta^2\le (c-r(1/2-q))n.
$$
Here $H$ is chosen large enough to absorb the constant errors. Hence $rq\le j$. Indeed if $rq>j$, then $jq>1$ and we could decrease $q$ slightly while satisfying all three constraints for $(r,j)$ in the [minimum](../../../../formalization/KiwiLean/P7a/Params.lean).

## Force saturation

Consider rows on one side $U$ with opposite side $W$. Suppose
$$
 |W|-k(b+D)-sD\ge D.
$$
Discard rows in small $U$-sides of omitted rectangles, and those in retained $U$-sides of size at most $\varepsilon n$. This loses at most $s(D+\varepsilon n)$ rows. In every surviving row with at most $k$ retained memberships, at most $k(b+D)+sD$ pairs are covered, by (5). There are at most $M/D\le\varepsilon n$ such rows. Thus [membership counting](../../../../formalization/KiwiLean/P7a/Saturation.lean) gives
$$
 j(n/2-(4+K)\varepsilon n)\le\sum_{v\text{ retained}} |U_v|\le r(qn/2+\varepsilon n),
 \qquad K=100c+1.
$$
Since $0\le r\le K$ is integral, $\varepsilon$ can be chosen in advance to force $rq=j$. Moreover every retained $U$-side exceeds $\varepsilon n$, since a smaller one would save $qn/2$ in the upper bound.

Apply this first with $U=Y$. The gap holds since $kq\le1$, $|X|\ge(n-s)/2$ and $H$ is large. Thus $rq=j$, and every retained $X$-side is at most $b+D$.

## Count the missing pairs

Let $C$ be a fixed constant sufficiently large in terms of $K,k,D$, chosen before $H$. If $n/2-kb-\Delta\ge C$, apply the same argument with $U=X$. Both sides of every retained rectangle are now at most $b+D$. We can [count again](../../../../formalization/KiwiLean/P7a/Product.lean), omitting only the at most $sD$ rows in small $X$-sides of discarded rectangles. At most $r(b+D)/j$ rows have $j$ or more retained memberships. Consequently
$$
 M\ge(n/2+\Delta-rb/j-C)(n/2-\Delta-kb-C).
$$
Set $x=k(L\sqrt n+H)-C$ and $g=(1-kq)n/2$. The factors are at least $x+\Delta$ and $x+g-\Delta$. We get $M+\Delta^2\ge x^2+xg$, also true if the gap condition failed, since then $\Delta>x+g$.

If $kq<1$, the term $xg$ alone exceeds $cn$ for sufficiently large $H$. Otherwise $r=k(k+1)$ and $x^2$ exceeds the edge budget by the definition of $L$. This [single comparison](../../../../formalization/KiwiLean/P7a/Sharp.lean) proves both cases.
