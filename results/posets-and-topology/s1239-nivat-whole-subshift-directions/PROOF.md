# Sharp-order bounds for the number of nonexpansive lines at Nivat complexity

Research draft, 18 December 2026. Proof and quantitative constants independently checked; exact priority remains provisional. This is an extremal theorem about **arbitrary, potentially nontransitive subshifts**. The many-direction lower examples are explicitly unions of distinct orbit closures. The known convex Nivat theorem confines any single low-complexity orbit closure to at most one nonexpansive line, so there is no corresponding extremal statement in that setting.

Write \(D_{A,B}=[0,A]\times[0,B]\cap\mathbb Z^2\) for nonnegative integers \(A,B\). For a finite-alphabet \(\mathbb Z^2\) subshift \(X\), write \(P_X(D)\) for the number of \(D\)-patterns of all its points, and let \(\mathcal N(X)\) be the set of unoriented lines for which no finite-thickness strip distinguishes every pair of points of \(X\).

**Theorem.** If \(P_X(D_{A,B})\le |D_{A,B}|\), every nonexpansive line is rational. Choosing one primitive vector \(v_\ell\) on each such line, one has
\[
 \sum_{\ell\in\mathcal N(X)} |(v_\ell)_1|\le A,\qquad
 \sum_{\ell\in\mathcal N(X)} |(v_\ell)_2|\le B. \tag{1}
\]
For \(A,B\ge1\), the maximum possible number of nonexpansive lines has sharp order, uniformly in the aspect ratio,
\[
 \Theta\bigl(1+\min\{A,B,(AB)^{1/3}\}\bigr). \tag{2}
\]
The same order holds if the subshift must be binary and of finite type. If \(A=0<B\) or \(B=0<A\) the maximum is exactly one, and if \(A=B=0\) it is zero.

In particular, writing \(M_N\) for the maximum with an \(N\times N\) square,
\[
 \frac{6}{4^{2/3}\pi^{2/3}}\le
 \liminf_{N\to\infty}\frac{M_N}{N^{2/3}}
 \le\limsup_{N\to\infty}\frac{M_N}{N^{2/3}}
 \le\frac{6}{2^{2/3}\pi^{2/3}}. \tag{3}
\]
The constants bracket the leading constant; no limit value is asserted.

## 1. An annihilator pays one primitive segment per direction

More generally let \(D\subset\mathbb Z^2\) be any nonempty finite set with \(P_X(D)\le |D|\). Label the alphabet by distinct integers. The differences between the \(D\)-patterns span dimension at most \(P_X(D)-1\), so there is a nonzero rational linear functional \(g\) on them which is constant on all patterns. Writing \(g\) as a Laurent polynomial of support in \(D\), this says \(g(T)(x-y)=0\) for all \(x,y\in X\), with \(T^u x(z)=x(z+u)\).

Fix a nonexpansive line with unit normal \(\nu\). For each integer \(i\ge1\), choose two points of \(X\) agreeing on \(|\nu\cdot z|\le i\) but differing outside it. Along a subsequence orient \(\nu\) so there is always a disagreement on its positive side. Choose a disagreement site \(p_i\) whose projection onto \(\nu\) is within \(1/i\) of the infimum of positive-side disagreement projections. The infimum need not be attained. Since \(\nu\cdot p_i>i\), for every fixed \(z\) with \(\nu\cdot z<0\) the original configurations agree at \(p_i+z\) for large \(i\): its projection is positive and strictly below the infimum of such disagreements. Translate by \(p_i\), fix the differing ordered origin symbols along a further subsequence, and pass to a limit by compactness. The resulting \(d=x-y\ne0\), with \(x,y\in X\), vanishes on the open negative half-plane and is annihilated by \(g\).

By the integer finite-range annihilator theorem of [Kari–Szabados, Theorem 11 and Corollary 12](https://arxiv.org/pdf/1605.05929), \(d\) is annihilated by a finite product of nontrivial differences \(T^h-1\). Each factor with \(\nu\cdot h\ne0\) can be cancelled on \(d\): the product of the other factors applied to \(d\) is zero on a possibly shifted parallel half-plane and is \(h\)-periodic, hence is identically zero by translating arbitrarily far into that half-plane. Not all factors can cancel as \(d\ne0\), so the line is rational. The remaining vectors are nonzero integer multiples of a primitive \(v\) along the line. For a common multiple \(q\) of those integers' absolute values, every remaining factor divides \(T^{qv}-1\) in the Laurent ring. Thus some power of \(T^{qv}-1\) annihilates \(d\), and boundedness along each arithmetic progression makes the first difference suffice. (A bounded bi-infinite sequence with some finite difference zero is constant.)

Choose a lattice basis \(v,w\) with \(\nu\cdot w>0\). Expand each \(qv\)-periodic row into its finite modes:
\[
 d(iv+jw)=\sum_{\zeta^q=1}\zeta^i a_\zeta(j).
\]
For some \(\zeta\), \(a_\zeta\) is nonzero and vanishes for \(j<0\). In these basis variables the annihilator says \(g(\zeta,T)a_\zeta=0\). If \(g(\zeta,Y)\) were a nonzero Laurent polynomial with highest exponent \(m\), evaluate that recurrence at \(j_0-m\) for the first nonzero entry \(j_0\) of \(a_\zeta\). The leading term is nonzero and the others zero, a contradiction. Therefore \(g(\zeta,Y)\equiv0\). In the original variables this says that the irreducible Laurent binomial \(\boldsymbol X^v-\zeta\) divides \(g\) over \(\mathbb C\); irreducibility follows by using the coordinate basis \(v,w\).

Select one such binomial for each distinct unoriented line. Distinct lines give nonassociate irreducibles in the Laurent polynomial UFD, so every finite product of selected binomials divides \(g\). Width in either coordinate is additive under multiplication: the extreme powers in that variable have coefficients in the Laurent domain on the other variable and cannot cancel. The width of the binomial in coordinate \(i\) is \(|v_i|\). Thus each finite selection costs its total widths in \(g\), and exceeds neither coordinate width of \(D\). This proves (1), and shows finiteness as the primitive vectors all have positive total width. Equivalently, the Newton polygon of \(g\) has as a Minkowski summand one primitive segment per line.

For completeness the whole-subshift formulation matters: a square can have many nonexpansive lines across a nontransitive union of periodic configurations even though the convex Nivat theorem forces each configuration individually to be periodic. An individual orbit closure then inherits that point's common nonzero period. Every line not parallel to such a shared period is expansive: its finite-width strip meets every orbit of translation by the common period. Thus any such individual low-complexity orbit closure has at most one nonexpansive line.

## 2. Upper and lower bounds uniformly over rectangles

Count first the \(s\) directions whose two coordinates are nonzero, using representatives with first coordinate positive. By (1), \(s\le\min(A,B)\). At most \(s/4\) have first coordinate greater than \(4A/s\), and at most \(s/4\) have second absolute coordinate greater than \(4B/s\). Therefore at least \(s/2\) lie in that two-dimensional integer box, with at most \(2(4A/s)(4B/s)\) possible points. Thus \(s^3\le64AB\). There are at most two coordinate directions. This proves the upper in (2), including the zero-width cases.

For the lower, for each primitive vector \(v\) let \(x_v(z)=\mathbf1_{\{z\in\mathbb Z v\}}\). Its orbit closure is precisely the set of indicators of affine integer lines parallel to \(v\), plus the all-zero point. Its direction is nonexpansive because one may compare zero with a translate of the line lying outside an arbitrarily thick given parallel strip. The quotient coordinate \(\det(v,z)\) enumerates lines, so it has at most \(B|v_1|+A|v_2|+1\) nonzero patterns on \(D_{A,B}\), in addition to zero. Consequently the union for a finite choice \(V\) of primitive directions has
\[
 P_X(D_{A,B})\le1+|V|+B\sum_{v\in V}|v_1|+A\sum_{v\in V}|v_2|. \tag{4}
\]
If desired replace this union by the binary shift of finite type allowing exactly those \(D_{A,B}\)-patterns; it contains the union, has exactly the same language on the specified window, and retains all its nonexpansive directions.

For \(A,B\ge1\) let \(s=\lfloor \min(A,B,(AB)^{1/3})/32\rfloor\). When \(s\ge1\), put \(U=\lfloor A/(8s)\rfloor,\ W=\lfloor B/(8s)\rfloor\). Each is at least two and \(UW\ge AB/(256s^2)\). At least \((2-\zeta(2))UW\) of the pairs \(1\le i\le U,\ 1\le j\le W\) are coprime, by discarding pairs simultaneously divisible by any integer \(k\ge2\). This number exceeds \(s\), since \(s^3\le AB/32^3\). Choose any \(s\) such vectors. Their coordinate sums are at most \(A/8,B/8\), so (4) is at most \(1+s+AB/4\le (A+1)(B+1)\). An absolute lower bound of one always holds for a nonsingleton window, from the union for the direction of a longest coordinate side (patterns then depend only on the other coordinate; for two-point windows the two constant patterns suffice, allowing a zero or one row). This treats \(s=0\) and proves (2).

## 3. Leading-constant bracket in a square

There are exactly \(2\varphi(j)\) primitive unoriented lattice directions of \(\ell^1\) length \(j\), also valid at \(j=1\) with the two axes. The classical totient sum and partial summation give
\[
 \#\{v:|v|_1\le T\}=\frac{6}{\pi^2}T^2+O(T\log T),\qquad
 \sum_{|v|_1\le T}|v|_1=\frac{4}{\pi^2}T^3+O(T^2\log T).
\]
Among a given number of directions the smallest total length is attained by taking the shortest first. Hence the upper budget \(2(N-1)\) from (1) gives the last inequality in (3): choose \(T=(\pi^2 N/2)^{1/3}(1+o(1))\) and bound the effect of a possibly partial terminal length level by \(O(T)\). In the other direction take every vector up to \(T=(\pi^2 N/4)^{1/3}(1-\varepsilon)\) for any fixed \(0<\varepsilon<1\). Formula (4) is then at most \(N^2\) for large \(N\), since its weighted main budget is at most \((1-\varepsilon)^3N(N-1)+o(N^2)\). Let \(\varepsilon\downarrow0\). This proves (3).

## 4. Source and exact distinction

[Cyr–Kra, *Nonexpansive Z²-subdynamics and Nivat’s conjecture*, Lemmas 3.2–3.3](https://sites.math.northwestern.edu/brk762/papers/nivat.pdf) already relate one-sided nonexpansive directions to lattice boundary edges of generating windows for a single orbit; the corresponding upper order also follows from a lattice-polygon edge count in that setting. [Kari–Moutot, *Nivat’s Conjecture and Pattern Complexity in Algebraic Subshifts*, §3](https://doi.org/10.1016/j.tcs.2019.02.006) explicitly describes the two parallel outer edges forced by a line factor. [Kari–Szabados](https://arxiv.org/abs/1605.05929) give the difference-operator input. The half-plane principal ideal lemma also appears in [Ho's 2026 rectangular Nivat project exposition, §4](https://raw.githubusercontent.com/boonsuan/nivat/main/paper/exposition.tex); the above special one-factor argument uses finite Fourier modes. Colle's [2023 periodic-decomposition work](https://arxiv.org/abs/2204.06658) treats exact directions of individual orbit closures under additional hypotheses, not a maximizing union at a prescribed window budget.

The proposed contribution is the extremal sharp order for \(\mathcal N(X)\) at **whole-language** complexity \(P_X(D)\le|D|\), including binary shifts of finite type, together with the two coordinate budgets and square leading-constant bracket. Targeted searches on Nivat complexity, nonexpansive-direction counts and lattice-polygon edge bounds did not locate this exact extremal statement. The individual rectangular conjecture has earlier Lean-backed proofs ([Ho 2026](https://github.com/boonsuan/nivat)), and all lattice-convex shapes already have a [separate version](https://aixiv.online/abs/2610.01298); no novelty for either assertion is claimed.