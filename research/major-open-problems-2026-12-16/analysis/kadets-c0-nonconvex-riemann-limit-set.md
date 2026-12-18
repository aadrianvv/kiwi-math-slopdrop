# Kadets–Kadets' c0 convexity question has a negative answer

There is a bounded Borel function \(f:[0,1]\to c_0\), all of whose values are finitely supported, whose norm-limit set \(I(f)\) of tagged Riemann sums is
\[
 [P_A,P_F]\ \cup\ [P_B,P_F],
 \qquad P_A=(0,0,0,\ldots),\quad P_B=(0,1,0,\ldots),\quad P_F=(1,0,0,\ldots).
 \tag{1}
\]
In particular \(c_0\) does not belong to the convex class of Kadets–Kadets. The distance from the midpoint of \(P_A,P_B\) to **every** tagged Riemann sum of this example is at least \(1/256\), even with no mesh restriction. Its weak sequential limit set is exactly the full triangle spanned by the displayed points.

## 1. The tags and coordinates

Choose strictly increasing positive integers \(L_m\). Write \(d_m=2^{-L_m}\), use the \(2^{L_m}\) dyadic cells of length \(d_m\), and in each cell with left endpoint \(v\) mark the three level-\(m\) tags
\[
 t_- =v+(\tfrac12-\eta_m)d_m,\qquad
 t_+=v+(\tfrac12+\eta_m)d_m,\qquad
 t_0=v+\tfrac12d_m,\qquad \eta_m=2^{-m-6}\sqrt2 .
\]
The first two are type \(A\), and \(t_0\) is type \(B\). The dyadic midpoints of different levels are distinct; equality between any irrational \(A\)-tags would force equality of their rational midpoint parts. Hence the tags are all distinct. The pure \(A\) partition at level \(m\) uses one \(A\)-tag in each half cell; the pure \(B\) partition uses the \(B\)-tag in the full cell. Denote by \(w_i^{m,\sigma}\) their weights for the tags of type \(\sigma\in\{A,B\}\) (respectively \(d_m/2,d_m\)). Increase \(L_m\) enough that, with \(N_{<m}\) the number of special tags of levels less than \(m\),
\[
 8N_{<m}d_m\le\varepsilon_m:=\min\{1/64,2^{-m}\},
 \qquad L_m-L_{m-1}\longrightarrow\infty .
 \tag{2}
\]
The latter condition is needed only for the optional weak-limit assertion.

The first two coordinates of \(f(t)\) are \((0,0)\) at \(A\)-tags, \((0,1)\) at \(B\)-tags, and \((1,0)\) at every other point (type \(F\)). All the additional coordinates at type \(F\) are zero. Add the following two finite families of coordinates for each level:

* **Cutoff tests.** For each union \(C\) of level-\(m\) dyadic cells, the coordinate labelled \((m,C)\) is \(|C|-\mathbf1_C(t)\) at every special tag of level at least \(m\), and zero elsewhere. Use half-open dyadic cells, with the last endpoint included if desired.
* **Within-level tests.** For each type \(\sigma\) at level \(m\) and each sign pattern \((\epsilon_i)_i\in\{-1,1\}^{\#\text{tags}}\) on those tags, the coordinate at tag \(i\) of this type and level is
\[
 \epsilon_i-\sum_j w_j^{m,\sigma}\epsilon_j ,
\]
and that coordinate vanishes at every other point.

These are countably many coordinates overall, each bounded by two. Any given special tag has only finitely many possibly nonzero coordinates, all from its own or earlier levels, so \(f(t)\in c_0\). The function is Borel since it differs from the constant \(P_F\) on only a countable set. Each pure partition gives exactly \(P_A\) or \(P_B\): its own within-level tests are centered, and its nonzero cutoff tests integrate exactly, since each interval in the partition lies within a cell of every relevant test level. Pure tags are interior to their intervals. The constant-type-\(F\) partitions give exactly \(P_F\), since the complement of the special tag set meets every open interval.

## 2. Two bounds for an arbitrary tagged sum

For a tagged partition, count every interval by its length, adding weights if the same tag occurs twice at adjacent endpoints. For a cutoff level \(m\), let \(p_m\) be the total weight of special tags of levels less than \(m\), and \(q_m\) that of special tags of levels at least \(m\). The old tags are finitely many, and each occurs at most twice; their intervals have total length \(p_m\) and disjoint interiors. Choose \(C\) as the union of level-\(m\) dyadic cells whose closures lie in the interior of one of these intervals. At most four cell lengths are lost per old interval, so by (2), \(|C|\ge p_m-\varepsilon_m\). No tag of level at least \(m\) can belong to \(C\), since it belongs to a different interval. Thus this cutoff coordinate of the sum is
\[
 |C|q_m\ \ge\ (p_m-\varepsilon_m)q_m . \tag{3}
\]
This estimate uses actual tag-interval incidence, not a sorting convention for the two templates.

At a single level \(m\), denote the actual weights of each type's tags by \(\ell_i^\sigma\), and their totals by \(u_\sigma\). Supremizing the absolute value over the corresponding within-level signs gives exactly
\[
 E_\sigma=\sum_i\big|\ell_i^\sigma-u_\sigma w_i^{m,\sigma}\big|.
 \tag{4}
\]
In each level-\(m\) cell, if either of its two \(A\)-tags is absent, that cell contributes at least \(u_A d_m/2\) to \(E_A\). Otherwise every interval tagged by its \(B\)-tag lies between the two \(A\)-tags. Indeed the order of tagged intervals is nondecreasing in their tags, and the interval tagged at \(t_-\) ends no earlier than \(t_-\), while the interval tagged at \(t_+\) starts no later than \(t_+\). This confines even two intervals with the \(B\)-tag to total length at most \(2\eta_m d_m\). Thus this cell contributes at least \((u_B-2\eta_m)d_m\) to \(E_B\). Summing over cells gives
\[
 E_A+E_B\ \ge\ \min\{u_A/2,\ u_B-2\eta_m\} . \tag{5}
\]
The inequalities hold for closed-interval tags as well as the convention of interior tags.

For an explicit midpoint gap, suppose a tagged sum were within \(e=1/256\) of \((P_A+P_B)/2\). Its fallback mass is \(<e\); its total \(B\)-mass is \(>1/2-e\), and total \(A\)-mass \(>1/2-2e\). By (3), there cannot be a cutoff with both \(p_m,q_m\ge1/8\), for it would make a coordinate at least \((1/8-1/64)/8=7/512>e\). Take the first level \(m\) at which the cumulative special mass through that level reaches \(1/8\). Special mass before it is \(<1/8\), and special mass after it must also be \(<1/8\), by the next cutoff. Hence \(u_A>1/4-2e\) and \(u_B>1/4-e\) at level \(m\). Since \(2\eta_m<1/10\), (5) gives \(E_A+E_B>2e\), contradicting (4) and the bound \(e\) on each extra coordinate. This proves the all-mesh uniform gap.

## 3. Exact norm and weak limit sets

For any sequence of partitions of mesh tending to zero, fixed within-level coordinates tend to zero, since their nonzero values occur at only finitely many tags. The full atomic tag-weight measures converge weakly to Lebesgue measure: each interval's tag value of a continuous scalar function differs from its whole-interval average by at most its mesh modulus of continuity. Pass to a subsequence on which the special-tag submeasures converge weakly to \(\beta\). Then \(0\le\beta\le\) Lebesgue, by domination against continuous nonnegative functions. Let \(\lambda=\beta([0,1])\). Any fixed cutoff coordinate \((m,C)\) has limit \(\lambda|C|-\beta(C)\): \(C\) has a finite boundary which is \(\beta\)-null, and the finitely many tags of level less than \(m\) have total interval weight tending to zero. But this same value appears for all coordinates labelled by the same \(C\) at later levels, since the dyadic grids refine. Therefore if the sums converge in norm **or weakly in \(c_0\)** to a vector, that vector's cutoff coordinates are all zero. Its first two coordinates encode \(a,b,r\ge0\) with \(a+b+r=1\) as \((r,b)\) (the limiting masses of \(A,B,F\)).

For a norm limit with \(a,b>0\), choose \(0<\delta<\min(a,b)/8\). For large sums in the sequence, no cutoff can have both old and late special masses at least \(\delta\): levels in any fixed initial range have old mass tending to zero, and at all sufficiently large levels \(\varepsilon_m<\delta/2\), so (3) would give a uniform \(\delta^2/2\) error in a coordinate converging uniformly to zero. Taking the first level \(m\) at which cumulative special mass reaches \(\delta\) shows that all but \(2\delta\) of the special mass lies at that one level. This level tends to infinity with the partitions, again by finiteness of every initial tag range. Thus its \(u_A,u_B\) are bounded below by positive constants, and (5) stays bounded away from zero as \(\eta_m\to0\). This contradicts (4) because all additional coordinates of the norm limit are zero. Therefore every norm limit has \(a=0\) or \(b=0\).

Conversely, for any \(\lambda\in(0,1)\), in each interval of a level-\(m\) pure partition take a subinterval of length \(\lambda\) times that interval's length containing its pure tag in its interior. Complete the partition with fallback tags on the complementary intervals. This multiplies all the pure tag weights by \(\lambda\), so every cutoff and within-level test is zero, and the sum is exactly \(\lambda P_\sigma+(1-\lambda)P_F\). The mesh still tends to zero. This proves (1).

To realize every point of the full triangle as a weak limit, split the level-\(m\) cells inside each level-\((m-1)\) cell into proportions \(a,b,r\) of pure-\(A\), pure-\(B\), and fallback cells, up to integer rounding. The proportions converge uniformly to their specified values by the scale gaps in (2). In each cell use the corresponding whole pure template or a fallback tag. A fixed earlier cutoff coordinate tends to zero because the special proportion is the same up to a vanishing error in every level-\((m-1)\) cell; fixed within-level coordinates vanish eventually. The sums are bounded, and bounded coordinatewise convergence in \(c_0\) is weak convergence by its \(\ell^1\) dual. Thus the weak limit set is precisely the full triangle.

## 4. Exact source and prior

Mikhail I. Kadets and Vladimir M. Kadets, [*Series in Banach Spaces* (Birkhäuser, 1997), Appendix §4, printed p. 131, PDF p. 13](https://link.springer.com/content/pdf/bbm:978-3-0348-9196-7/1#page=13), define the convex class \(\mathrm{CONV}\) by convexity of this norm-limit set for every bounded \(f\), and explicitly ask whether \(c_0\) belongs. This is [José Rodríguez's 2016 Problem 3.3](https://arxiv.org/pdf/1607.07787#page=9). [Denys Slobodianiuk (2023), §1, PDF p. 2](https://arxiv.org/pdf/2308.03178#page=2) again explicitly records the \(c_0\) case as unresolved, and its multifunction and finite-dimensional results concern different scopes.

The closely related older Kadets examples, [1984 Theorem 2](https://doi.org/10.1007/BF01139857) and 1997 Appendix §§2–3, use two tag types and squeezed intervals to show nonconvexity for \(\ell^1\)-valued functions, not \(c_0\); the 1997 book also records the general star-shapedness phenomenon for separable targets, consistent with (1). Here the pointwise-finitely-supported family of cutoff tests detects an appreciable split across different levels, and the within-level signs replace an \(\ell^1\) norm only where a single finite scale is active. This is why the obstruction nevertheless belongs to \(c_0\). A targeted follow-up search did not locate an earlier \(c_0\) resolution. The full classification of Banach spaces in \(\mathrm{CONV}\) is a separate question.

[V. M. Kadets’s 1988 paper](https://www.mathnet.ru/eng/ivm8015), printed p. 46, already explicitly asks both the c₀ convexity question and whether its norm and weak limit sets coincide. His Theorem 2, printed p. 40, establishes weak-limit convexity in spaces containing no isomorphic ℓ¹. The explicit c₀ example above answers the two questions negatively together; weak convexity itself is not a new claim. See also the [general realization theorem](kadets-c0-realization-of-norm-weak-pairs.md).
