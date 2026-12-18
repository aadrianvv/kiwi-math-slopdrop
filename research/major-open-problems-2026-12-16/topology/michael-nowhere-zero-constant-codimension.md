# Michael's nowhere-zero selection problem for separable Banach targets

**Theorem.** Let \(X\) be paracompact Hausdorff and \(E\) a separable infinite-dimensional real Banach space. Fix an integer \(k\ge0\). Suppose \(x\mapsto H_x\) is lower semicontinuous and every \(H_x\subset E\) is a closed linear subspace of codimension exactly \(k\). Then there is a continuous \(f:X\to E\) with \(0\ne f(x)\in H_x\) for every \(x\). More strongly, for any continuous selection \(f_0\) and any continuous tolerance \(r:X\to(0,\infty)\), one can impose \(\|f(x)-f_0(x)\|<r(x)\) everywhere. No covering dimension or \(C\)-space assumption on \(X\).

**Exact target.** [Ernest Michael, *Some Problems*, in *Open Problems in Topology* (1990), Chapter 17, Question 3.2 / Problem 395, printed pp.275–276](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf#page=258) asks for a nowhere-zero selection for l.s.c. fields of closed linear subspaces of deficiency one or finite deficiency. Remarks 3.5–3.8 distinguish compact metric bases (still open there), finite-dimensional bases, counterexamples with merely infinite-dimensional fibers, and the positive result for Hausdorff-continuous unit slices. [Gutev, *Selections and higher separation axioms* (2020), Question 32, p.37](https://www.jstage.jst.go.jp/article/qagt/38/1/38_1/_pdf/-char/en#page=37) restates the problem, and Corollary 6.18 gives the \(C\)-space case. This note answers the codimension-one question for separable targets on the full base class, and likewise for every fixed common finite codimension. It makes no claim for varying finite codimensions or nonseparable targets. The separate weak-star dual statement mentioned in Remark 3.9 has already been addressed by [Topology by Example](https://topologybyexample.com/lean/OpenProblems/Resolved/Opit1GeneralContinuaAlgCp.html); that is not a theorem about these l.s.c. fields. Their [separate record of Question 32](https://topologybyexample.com/lean/OpenProblems/QagtPartQ2.html) retains the general problem. Targeted searches under Michael/Gutev/Cauty and zero-avoiding selections did not locate the present separable-target statement; the counterexamples for unrestricted infinite-dimensional fibers do not address the finite-deficiency assumption (see Michael Remark 3.7 and Gutev p.37).

## 1. Closed transverse charts

Lower semicontinuity means that \(\{x:H_x\cap O\ne\varnothing\}\) is open for each open \(O\subset E\). Thus \(x\mapsto d(v,H_x)\) is upper semicontinuous for each fixed \(v\in E\).

Choose a countable dense subset of \(E\), and consider the \(k\)-spaces \(V\) spanned by independent \(k\)-tuples from it. For \(k>0\) these are a countable collection. For each such \(V\) and integer \(m\ge1\), let
\[
F(V,m)=\{x:d(v,H_x)\ge m^{-1}\|v\|\text{ for every }v\in V\}.
\]
These sets are closed by the distance observation. They cover \(X\): at a specified \(x\), the quotient map onto the \(k\)-dimensional \(E/H_x\) maps the dense set densely, so some tuple has independent images. Its span is a complement and the minimum quotient norm on its unit sphere is positive.

On \(F=F(V,m)\), let \(P_x\) be the projection onto \(V\) along \(H_x\). Complementarity uses the exact codimension \(k\): injectivity of the \(k\)-dimensional \(V\) in the quotient gives surjectivity as well. Since \(d(P_x b,H_x)=d(b,H_x)\), \(\|P_x b\|\le m\,d(b,H_x)\) and \(\|P_x\|\le m\). These projections are strongly continuous on \(F\). Indeed, fixing \(x\in F\) and \(b\in E\), for \(y\in F\)
\[
\|P_y b-P_x b\|=\|P_y(b-P_x b)\|
  \le m\,d(b-P_x b,H_y)\longrightarrow0 ;
\]
the limit follows from upper semicontinuity at distance zero. Let \(Q:E\to V\) be any bounded projection (extend coordinate functionals by Hahn–Banach) and \(W=\ker Q\). The maps \(J_x=(I-P_x)|_W:W\to H_x\) are isomorphisms with inverse \((I-Q)|_{H_x}\), are uniformly bounded by \(m+1\), and \((x,w)\mapsto J_xw\) is jointly continuous on \(F\times W\) by strong continuity and that bound. For \(k=0\), take the single chart \(F=X\), \(J_x=I\).

## 2. Small zero-avoiding change on a chart and relative extension

Let \(s\) be a continuous selection on all of \(X\) and \(\eta>0\) a continuous function on \(X\). On a closed chart \(F\) use a bound \(C\ge1\) for the \(J_x\) and let \(\tau=\eta/(4C)\). Pull back \(s|_F\) by \((I-Q)|_{H_x}\) (by the identity if \(k=0\)), then divide by \(\tau\) to obtain a continuous \(b:F\to W\). The fixed \(W\) is separable and infinite-dimensional. Let \(D\subset W\) be a dense countable-dimensional linear subspace; it is proper, since it is a countable union of finite-dimensional closed nowhere dense subspaces. There is a continuous \(a:F\to D\) (with the ambient norm topology) satisfying \(\|a(x)-b(x)\|<1\): take a locally finite partition of unity on the closed paracompact \(F\) subordinate to preimages of the open unit balls about a countable dense subset in \(D\), and average the corresponding centers. Choose \(w\in W\setminus D\) of norm less than \(1/2\). The change prescribed on \(F\),
\[
g(x)=\tau(x)J_x(a(x)+w),
\]
is continuous, nonzero (by injectivity and \(a(x)+w\ne0\)), and differs from \(s(x)\) by less than \(\eta(x)/2\).

The clipped values
\[
\Psi(x)=H_x\cap\overline B(s(x),\eta(x))
\]
are nonempty closed convex and l.s.c.: for any open test set meeting a clip at \(x\), move a point of the intersection slightly toward \(s(x)\) to ensure the strict ball inequality while remaining in the test set. Continuity of the center and radius and l.s.c. of \(H_x\) then retain a point of intersection nearby. The multimap equal to \(\{g(x)\}\) on \(F\) and \(\Psi(x)\) off \(F\) is still l.s.c. At \(x\in F\), \(g(x)\) is strictly inside the clipping ball, so the same neighborhood argument works off \(F\), while continuity of \(g\) works on \(F\). Off \(F\), this follows on the open complement. Apply [Michael's convex-valued selection theorem](https://doi.org/10.2307/1969615), Theorem 3.2'', to get a continuous selection \(s'\) of this multimap. It selects from \(H_x\) everywhere, is nowhere zero on \(F\), and satisfies \(\|s'-s\|\le\eta\) pointwise.

## 3. Combining the countably many charts

Enumerate the closed charts as \(F_1,F_2,\ldots\), repeating a chart as needed. Starting with \(f_0\), use §2 at step \(j\) to obtain \(f_j\) nonzero on \(F_j\). After step \(i\), choose a continuous \(\delta_i:X\to(0,1]\) agreeing with \(\min(1,\|f_i\|)\) on \(F_i\). This is possible by extending its continuous reciprocal on the closed \(F_i\) via the unbounded Tietze theorem (paracompact Hausdorff implies normal), clamping that extension below at \(1\), and taking the reciprocal.

At step \(j\) set
\[
\eta_j(x)=2^{-j-1}\min(1,r(x),\delta_1(x),\ldots,\delta_{j-1}(x)).
\]
The changes are uniformly summable, so \(f=\lim_j f_j\) exists continuously in the Banach space and belongs to every respective closed \(H_x\) pointwise. Its total change from \(f_0\) is at most \(r(x)/2\), as required. For any \(x\in F_i\), its change from \(f_i(x)\) is bounded by \(2^{-i-1}\delta_i(x)\le\tfrac12\|f_i(x)\|\). Thus \(f\) cannot vanish on \(F_i\), and the charts cover \(X\). Choosing \(f_0=0\) gives existence without any initial choice. QED.
