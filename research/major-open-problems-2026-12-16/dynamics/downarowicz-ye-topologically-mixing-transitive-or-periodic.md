# A topologically mixing transitive-or-periodic homeomorphism

**Theorem.** There exists a compact metric homeomorphism that is topologically mixing and nonminimal, and for which every point is either forward transitive or periodic. This answers the mixing part of T. Downarowicz and X. Ye's [Question 1, *When every point is either transitive or periodic*, Colloq. Math. 93 (2002), p. 149](https://www.impan.pl/shop/en/publication/transaction/download/product/87399#page=13) in its strongest stated form, and the authors' [separately posted problem](https://imath.kyiv.ua/~skolyada/DY1.pdf), which explicitly requires the positive-time action. This is a different system from the [uniformly rigid example](downarowicz-ye-uniformly-rigid-transitive-or-periodic.md) addressing the last sentence of Question 1.

The mechanism is a mixing suspension whose roof has exactly the same sum as the constant unit roof on **every** periodic orbit. Finite-stage roofs are unit plus continuous coboundaries, but their limit need not be an actual coboundary. Each stage attains finitely many exact elapsed times on distinctly chosen periodic orbits, and leaves all previously used periodic orbits fixed.

## 1. A period-preserving mixing roof

Let \(S\) be a topologically transitive homeomorphism of a compact metric space \(X\) with dense periodic and dense aperiodic points. We prove that for every \(0<\varepsilon<1/4\) there is a continuous roof \(f>0\) with \(\|f-1\|_\infty<\varepsilon\) and
\[
 \sum_{j=0}^{p-1} f(S^j x)=p\quad\text{whenever }S^px=x,                 \tag{1}
\]
such that the time-one map \(\Phi^1\) on its suspension is topologically mixing.

Use suspension coordinates \((x,h)\) with \(0\le h\le f(x)\), identifying \((x,f(x))=(Sx,0)\), and let the flow increase the physical height \(h\) at unit speed. Normalizing height to \(h/f(x)\) identifies the underlying space with the usual compact metric unit mapping torus. Its interior \(X\times(0,1)\) in normalized heights is open dense, so it suffices to test ordered pairs of nonempty product charts there. Fix a countable list of all pairs
\[
       (U_i\times I_i,V_i\times J_i),\quad i\ge1,
\]
from a product basis, with normalized intervals \(I_i,J_i\subset(0,1)\), and choose \(\alpha_i\in I_i\), \(\beta_i\in J_i\). For each \(i\), transitivity and density of periodic points give a nonempty open \(U_i\cap S^{-k_i}V_i\) and a periodic point in it with period \(d_i\). Thus \(U_i\cap S^{-k}V_i\) is nonempty for all \(k\in k_i+d_i\mathbb Z_{\ge0}\). Also **every** nonempty open set contains periodic points of arbitrarily large minimal period: the union of \({\rm Fix}(S^j)\) for \(j\le M\) is closed and contains no nonempty open set by dense aperiodic points, so its complement in the given open set contains a periodic point.

Starting with \(b_0=0\), we make roofs \(f_s=1+b_s\circ S-b_s\) by \(b_s=b_{s-1}+g_s\). Prescribe slope budgets \(\delta_s=\varepsilon 2^{-s-1}\). Write \(D_s=\max_{i\le s}d_i\), and before constructing any transfer define deterministic bounds
\[
 B_0=0,\qquad A_s=D_s+2B_{s-1}+2,\qquad B_s=B_{s-1}+A_s,\qquad
 L_s=1+\lceil A_s/\delta_s\rceil .
\]
Fix strictly increasing integers \(N_s\ge 2L_s+4+\max_{i\le s}k_i\). In particular \(N_{s+1}\) depends only on these deterministic bounds, not on any witness selected at stage \(s\). At stage \(s\) we hit every integer \(N_s\le n<N_{s+1}\) for chart pairs \(i\le s\), keeping \(\|g_s\|_\infty\le A_s\) and \(\|g_s\circ S-g_s\|_\infty\le\delta_s\). Thus inductively \(\|b_s\|_\infty\le B_s\) and all roofs take values in \((1-\varepsilon,1+\varepsilon)\).

For each of this stage's finitely many pairs \((i,n)\), take \(k\in k_i+d_i\mathbb Z_{\ge0}\) with \(n\le k<n+d_i\). Select \(x\in U_i\cap S^{-k}V_i\) periodic with minimal period exceeding \(k+2L_s+10\) and all periods used so far, and let \(y=S^kx\). These are distinct periodic orbits, including across earlier stages. The old elapsed time from \((x,\alpha_i f_{s-1}(x))\) to \((y,\beta_i f_{s-1}(y))\) following \(k\) base steps is
\[
 E=k+b_{s-1}(y)-b_{s-1}(x)-\alpha_i f_{s-1}(x)+\beta_i f_{s-1}(y).
\]
The required adjustment \(a=n-E\) satisfies \(|a|\le A_s\). We arrange \(g_s(x)=g_s(Sx)=0\) and \(g_s(y)=g_s(Sy)=a\). Then the individual source and target roof values do not change, keeping their normalized heights, and the \(k\)-step cumulative roof value changes by \(g_s(y)-g_s(x)=a\). The new elapsed time is exactly \(n\).

Here is a simultaneous continuous construction of all those values. Set \(L=L_s\) and for this witness choose an open neighborhood \(W\) of \(y\) such that all closed support neighborhoods at levels \(S^jW\), \(-L-1\le j\le L+2\), are disjoint across levels and across all stage witnesses. Require them also to avoid every previous witness's entire periodic orbit and all current \(x,Sx\). There are only finitely many points to separate: the minimal-period and \(k\ge2L+4\) conditions verify the disjointness of the center orbit labels from \(x,Sx\), and different witnesses have different orbits. Shrink neighborhoods using the finitely many continuous iterates, and choose a continuous \(0\le\chi\le1\) with \(\chi(y)=1\) and support in \(W\). For this witness use transfer
\[
   \sum_{j\in\mathbb Z} a\bigl(1-\operatorname{dist}(j,\{0,1\})/L\bigr)_+
                        \chi(S^{-j}z).
\]
The height coefficients equal \(a\) at levels \(0,1\), vanish beyond the stated level range, and have successive differences at most \(|a|/L\). Let \(g_s\) be the sum of these transfers over the distinct witnesses. In \(g_s\circ S-g_s\) the coefficients are their successive differences. The supports of the shifted bumps, including the levels used by this difference, are disjoint, so the bounds are the maxima \(|a|\le A_s\) and \(|a|/L\le\delta_s\), not sums over the witnesses. All previous periodic orbits see \(g_s=0\) identically, hence their roof values are unchanged. This proves the stage assertions.

The \(f_s\) converge uniformly to a continuous positive \(f\). Telescoping proves (1) for each \(f_s\) and then for \(f\). The entire orbit of each used witness is unchanged at every later stage, so its exact hit at time \(n\) persists in the suspension under \(f\). For fixed \(i\), every integer \(n\ge N_i\) occurs in one stage interval with \(s\ge i\), so this gives topological mixing of \(\Phi^1\).

## 2. Pointwise transitivity of all nonperiodic lifts

Suppose now that every point of the base \(X\) is forward transitive or periodic. Periodic base points of period \(p\) give periodic points of the time-one map by (1). To handle **every** remaining point, not merely a residual set, consider the circle skew product
\[
   K(x,\theta)=(Sx,\theta+f(x)\bmod 1).
\]
It is topologically transitive. Indeed, for two product open sets \(U\times I,V\times J\), choose phases \(\theta\in I,\theta'\in J\). Since \(\inf f>1/2\), take physical heights \(a,b\in(0,\inf f)\) with \(a-b=\theta'-\theta\bmod1\). Take small intervals \(A,B\) around \(a,b\) in this height range with \(\theta+A-B\subset J\bmod1\). Mixing of \(\Phi^1\) gives an integer time \(n>2\) taking some \((x,a')\in U\times A\) to \((y,b')\in V\times B\) in physical coordinates. For some \(k\ge1\), \(y=S^k x\) and
\[
     n=\sum_{j=0}^{k-1} f(S^jx)-a'+b'.
\]
Hence \(K^k(x,\theta)\in V\times J\), proving the claimed open-set transitivity.

In a transitive compact-circle skew product every point over a forward transitive base point is itself forward transitive. To see this, choose one point \((x_*,\theta_*)\) with dense forward orbit by the usual countable-basis Baire argument. Every point over \(x_*\) has dense forward orbit because circle rotations commute with \(K\). The forward orbit closure of any lift of a forward transitive point projects onto \(X\) by compactness and therefore meets that fibre; its forward invariance forces it to be the whole skew product.

Now start at an arbitrary suspension point \((x,h_0)\) over a forward transitive base point. Given any open target, choose a physical product chart \(V\times J\) contained in it, with \(0<\inf J<\sup J<\inf_{x\in V}f(x)\); such a chart exists inside its nonempty intersection with the interior of the mapping torus. The \(K\)-orbit of \((x,-h_0\bmod1)\) hits \(V\times(-J\bmod1)\) at arbitrarily large steps \(k\), since a dense orbit in this circle product visits every open set infinitely often. Then for some \(h\in J\),
\[
    \sum_{j=0}^{k-1} f(S^j x)-h_0+h
\]
is a positive integer. This is precisely the elapsed time to \((S^kx,h)\) in the target. Thus every such point is forward transitive under the time-one map.

## 3. The published starting system suffices

Use Downarowicz–Ye's [Theorem 2 and Theorem A](https://www.impan.pl/shop/en/publication/transaction/download/product/87399#page=5) for an original nonminimal one-sided ToP system with dense periodic points. Its surjectivity follows from recurrence, as noted in the paper. Its natural extension is a compact metric homeomorphism with the same forward ToP property and with dense periodic points. Here are the checks. A finite-coordinate open cylinder in the natural extension specifies a nonempty open condition on the earliest coordinate, obtained by pulling the remaining coordinate conditions back by the appropriate forward powers. If the zeroth coordinate is forward transitive, its forward orbit satisfies every such condition at arbitrarily late times, so the lifted point is forward transitive. If the zeroth coordinate is periodic, every earlier coordinate is eventually periodic and hence periodic by ToP and nonminimality. A periodic preimage of a periodic point must belong to the same finite cycle, so the full history is the periodic one. Every nonempty open cylinder has such a periodic history by density of periodic points in the base. Also the lifts of an aperiodic forward transitive orbit supply dense aperiodic points. This gives the hypotheses of Sections 1 and 2 without relying on the separate uniformly rigid construction.

The resulting time-one map has both periodic and forward transitive points and is nonminimal. Its space has no isolated points, since it is a suspension. It is therefore a topologically mixing ToP \(\mathbb N\)-action in the authors' literal sense.

**Prior scope.** Day's [2025 article, Theorems 3.1 and 3.6](https://arxiv.org/pdf/2501.15323#page=7) characterizes mixing using period data under additional Walters-regularity and symbolic hypotheses (synchronizing words or beta shifts); these hypotheses are not asserted here. In particular a positive continuous roof in the uniform closure of coboundaries is not thereby continuously cohomologous to a constant. The level-by-level argument above makes use of exactly this distinction. Day’s [Question 3.13](https://arxiv.org/pdf/2501.15323#page=10) explicitly asks about continuous roofs with setwise-commensurate flow periods; the full-shift application of Section 1 is treated separately. Downarowicz and Ye separately remarked about two-sided full-orbit transitivity; their earlier examples there do not give this positive-time conclusion. Focused searches of the original question, later citations, and related mixing suspension papers did not locate an earlier answer to the exact ToP mixing question; that is not a certification of priority.
