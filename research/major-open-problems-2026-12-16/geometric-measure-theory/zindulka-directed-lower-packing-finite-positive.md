# Finite positive directed lower packing premeasure with zero directed box premeasure

Research manuscript, 18 December 2026. Independently checked within the project; not externally refereed. Distinct example from the finite-positive ordinary lower-packing and the nonsemifinite examples.

**Theorem.** For every $0<s<1$ there is a compact $X\subset[0,1]$ such that
\[
 \overrightarrow\nu^{\,s}(X)=0,\qquad
 0<\overrightarrow{\mathcal P}^{\,s}(X)<\infty,\qquad
 \underline{\mathcal P}^{\,s}(X)=0 .
\tag{1}
\]
This answers [Zindulka, *Packing measures and dimensions on cartesian products*, Question 6.6(iii), published p. 418](https://mat.fsv.cvut.cz/zindulka/papers/product.pdf#page=19), Publ. Mat. 57 (2013), 393–420, [DOI](https://doi.org/10.5565/PUBLMAT_57213_06). Exact-question searches did not locate a previous example.

Use the original Definitions 2.4–2.8. A weak packing satisfies $|x_i-x_j|>\max(r_i,r_j)$. The lower box premeasure is $\nu_0^s(E)=\liminf_{r\downarrow0}r^s C_r(E)$ where $C_r$ is strict $r$-separation capacity. The lower packing premeasure $\underline{\mathcal P}_0^s(E)$ takes the infimum, over scales $\Delta\subset(0,\infty)$ accumulating at zero, of the limiting maximal $s$-weight of arbitrarily fine $\Delta$-radius packings. The directed construction is $\inf_{E_m\uparrow E}\sup_m u_0(E_m)$; the ordinary outer measure is the infimum of sums of $u_0$ over countable covers.

## 1. A regular core on good levels and spines on bad levels

Choose $a\in(0,1/2)$ and $\sigma=s\log_2(1/a)\in(0,1)$. Use the output digit embedding
\[
                      y\mapsto (1-a)\sum_{j\ge1} y_j a^{j-1}.
\]
Depth-$n$ cylinders have diameter at most $a^n$; distinct such cylinders are at distance at least $b a^n$ with $b=(1-2a)/a>0$. Fix once and for all $b'\in(0,\min(1,b))$, and let $h=\lceil\log_{1/a}(1/b')\rceil$.

Construct a homogeneous binary digit core $C$ by designating digit positions as free or forced zero. Its free-digit count is $K_C(n)$. On all stages designated good, $K_C(n)=K(n):=\lfloor\sigma n\rfloor$. The following deterministic schedule chooses the intervening bad blocks. Initially follow the nominal clock $K$ and set $g_0=0$. Given the previous checkpoint $g_{i-1}$, choose a bad start $B_i>g_{i-1}/(1-\sigma)+2$. From $B_i$ through the trough $T_i=B_i+i$, add no free digits. After $T_i$, make every digit free until the core first catches up with $K(n)$ at $R_i\ge T_i$. This occurs since $K(n)$ advances by 0 or 1 per step and holds infinitely often. All stages $B_i,\ldots,R_i$ inclusive are called bad, even if the last is already on time. Outside the bad blocks follow $K$ and call those stages good. Choose the next checkpoint $g_i>R_i+h+2$, in the good stages before the next bad start, large enough that
\[
               a^{s g_i} M_i\le2^{-i},\qquad
               M_i=1+\sum_{n\le R_i} n2^n .
\tag{2}
\]
The right side defining $M_i$ depends only on the schedule so far, so this selection is not circular. At $T_i$ the normalized count of all core prefixes is bounded by
\[
          a^{sT_i}\,2^{K_C(T_i)}
          =2^{K(B_i-1)-\sigma T_i}\le2^{-\sigma(i+1)}.
\tag{3}
\]
Give $C$ its fair Bernoulli probability measure $\mu$ on the free digits. A depth-$n$ cylinder meeting $C$ has mass $2^{-K_C(n)}$, in $[a^{sn},2a^{sn}]$ at good stages.

At each stage $n$ first put all eventually-zero representatives of the core's depth-$n$ cylinders into a list of spines (no duplicates, in a fixed order), then at **bad stages only** adjoin the following bushes from each listed spine $x_j$ (index $j$), without letting newly added bush points generate their own bushes until a later stage. Put
\[
                         \ell_{j,n}=\lceil(1-\sigma)n\rceil+j .
\]
If $\ell_{j,n}<n$, the stage-$n$ bush of $x_j$ consists of all extensions of its $\ell_{j,n}$-prefix to length $n$, followed by zeros. Append all new elements to the list after this operation, without repetitions. There are at most $n$ eligible spines at stage $n$ and each bush gives at most $2^n$ points; this verifies the deterministic bound $M_i$ for all bushes ending by $R_i$. Let $S$ be the countable set listed and $X$ its closure under the output digit embedding. It contains $C$, and every nonempty relatively open cylinder of $X$ contains a spine.

## 2. Directed box zero and finite packing upper bound

For a compact $E\subset X$ disjoint from its first $J$ spines, choose a finite depth $L$ such that the depth-$L$ cylinders meeting $E$ contain none of those spines. At a given later depth $k$, count its prefixes by core prefixes, bushes starting below depth $L$ (only finitely many points), and each non-core prefix's first introduction by a bush with $\ell_{j,n}\ge L$. The latter bush, if charging a prefix in $E$'s cylinders, must be rooted there, so $j>J$. It introduces no prefix if $\ell_{j,n}\ge k$, and otherwise at most $2^{\min(k,n)-\ell_{j,n}}$ prefixes. After multiplication by $a^{sk}=2^{-\sigma k}$ this is at most $2^{-j}2^{-\eta|n-k|}$ for $\eta=\min(\sigma,1-\sigma)>0$. Sum over $n,j$ and use (3) along the troughs $k=T_i$. Closure adds no finite prefixes because cylinders are clopen. Each strictly $a^k$-separated set uses at most one point of each $k$-cylinder. We conclude, with $K_\eta=\sum_{z\in\mathbb Z}2^{-\eta|z|}$, that
\[
                           \nu_0^s(E)\le K_\eta 2^{-J}.
\tag{4}
\]
For each $J$ exhaust $X$ by its first $J$ spines together with the closed sets of points at distance at least $1/m$ from those spines. The finite spine set adds $o(1)$ to normalized counts. By (4) all members of this increasing exhaustion have box premeasure at most $K_\eta2^{-J}$. Let $J\to\infty$ to get $\overrightarrow\nu^{\,s}(X)=0$. Also (4) gives $\nu_0^s(E)=0$ for every compact $E\subset X\setminus S$.

For the packing upper bound use only the radii $\Delta_*=\{a^{g_i}:i\ge1\}$. At depth $g_i$ there are at most $M_i$ non-core prefixes in $X$: all earlier bushes together have at most $M_i$ points, while for every future bad stage $n$ one has $(1-\sigma)n>g_i$. A future bush therefore stays in an already present $g_i$-prefix; this remains true inductively when its spine itself was added after $g_i$. Core seeds add only core prefixes. In any packing along $\Delta_*$ the cylinders of the centers at the corresponding depths $g_i$ are pairwise incomparable; inclusion would put both centers at distance no more than a selected radius. Those cylinders which meet $C$ have $\mu$-mass at least the selected radius to the power $s$, and are pairwise disjoint. Their total weight is at most 1. For the others the total weight is at most $\sum_i a^{s g_i}M_i\le1$ by (2). Thus $\underline{\mathcal P}_0^s(X)\le2$ and the directed lower packing premeasure is finite.

## 3. Positive directed packing from every increasing cover

Take any increasing cover $E_m\uparrow X$ by arbitrary subsets. Their closures in $X$ are an increasing closed cover, and Baire gives one closure containing a nonempty relatively open cylinder $U$. A later closure $F=\overline E_m$ still contains $U$ and has $\mu(F)>1/2$ by continuity from below. The strict packing convention gives $\underline{\mathcal P}_0^s(F)=\underline{\mathcal P}_0^s(E_m)$: any finite packing can be moved into the dense subset, keeping its radii, and then one takes suprema and infima.

Fix an arbitrary scale $\Delta$ accumulating at zero, and associate each small $r\in\Delta$ to the unique $n$ with $b'a^{n+1}<r\le b'a^n$. If arbitrarily small such radii are associated to good stages, take at each one a center from every depth-$n$ cylinder that meets $F\cap C$. Their distances are greater than $r$. The number of centers is at least $\mu(F)/(2a^{sn})$ by the good-stage mass formula. This supplies uniform packing weight at least $(b')^s a^s/4>0$ at arbitrarily small radii.

Otherwise arbitrarily small selected radii are associated to bad stages. Choose a spine $x_j\in U$. For sufficiently large associated $n$, its bad-stage bush exists and is contained in $U$, and supplies $2^{n-\ell_{j,n}}-1$ distinct permissible depth-$n$ centers after omitting the cylinder of $x_j$. Their weight at the one radius $r$ is at least $c_{a,s,b'} 2^{-j}>0$. Choose each next radius with its $\ell_{j,n}$ at least the previous depth $n$. The next and all later centers then stay in precisely the previously unused $x_j$-cylinder. They are at distance at least $b a^n$ from any earlier center of that stage, which exceeds the larger, earlier radius. Hence arbitrarily many such families combine at arbitrarily fine levels, proving infinite scaled packing premeasure in this second case. In both cases the scaled lower bound is at least $(b')^s a^s/4$, independently of $\Delta$. This proves $\sup_m\underline{\mathcal P}_0^s(E_m)\ge(b')^s a^s/4$ for every exhaustion, so $\overrightarrow{\mathcal P}^{\,s}(X)>0$.

Finally, $\nu_0^s(E)=0$ always implies $\underline{\mathcal P}_0^s(E)=0$: choose strictly decreasing radii $r_j$ with $r_j^s C_{r_j}(E)\le2^{-j}$; a mixed packing using this scale has at most the corresponding tail sum of weights. Thus every compact $E\subset X\setminus S$ has zero ordinary lower packing measure by (4). The whole $X$ has finite ordinary lower packing measure by §2. If it were positive, atomlessness at singletons, countability of $S$, and inner regularity of this finite Borel measure would give a positive-measure compact subset of $X\setminus S$, impossible. This proves the last assertion of (1).
