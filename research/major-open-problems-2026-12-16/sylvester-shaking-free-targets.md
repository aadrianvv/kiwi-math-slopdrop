# Arbitrary endpoint degrees: the free-target shaking comparison

This treats the orientations with no reciprocal pair in the forest expansion, for all sample sizes and all endpoint powers, and develops auxiliary identities for the remaining orientations. It is not by itself the triangle minimum.

## 1. Parking operators

Use the notation of the [forest reduction](sylvester-shaking-forest.md) and [one-endpoint theorem](sylvester-shaking-reimer.md). After the left Doob transform, put $d_i=x_i/(R-x_i)$ and $y_i=1/d_i=(R-x_i)/x_i$. The transformed walk on the grid is the coordinate martingale in $y$, with absorbing boundary at $0$ (the old right endpoint), and with the convention that a start beyond all available targets reaches the greatest available $y$ for certain. This follows by the Doob formula, or by hitting a fixed finite set: between two targets the hitting probabilities are linear in $y$, above all of them the walk must cross the top one on its way to $0$. Here and below a walk fails when its first hit is $0$.

For a finite set $U$ of target sites, $T_z f(U)$ means: start at $y=z$, take the first target in $U$, remove that target, and evaluate $f$ on the remainder, with value zero on failure and expectation over the walk. Write $T_P$ for the composition dispatching the list $P$ of starts in order. Let $A_E f(U)=f(U\cup E)$ for a fixed set of extra targets disjoint from $U$. Use a formal variable $t$ and define
\[
  \phi(U)=\sum_{j=0}^{|U|} w_j(U)t^j,\qquad
  w_j(U)=\prod_{\text{$j$ largest $d$ values in $U$}} d,
  \qquad W(U,V)=\phi(U)\phi(V).
\]
Use $w_0=1$, and $w_j=0$ for $j>|U|$.

As in §1 of the one-endpoint note, multiply transformed parking weights by the constant $\prod_{\rm chips}x_k/\prod_{\rm targets}x_i$ counting just interior chips in the numerator. Each remaining left endpoint label then contributes $1$ in transformed units, and each right endpoint label occupying site $i$ contributes $d_i$. For a fixed number $j$ of right endpoint labels of one color, those labels occupy the $j$ largest $d$ values of that color after the interior chips park. The numbers of left labels of both colors are then uniquely determined. Thus the needed weight at $b$ total right labels is the coefficient of $t^b$ in
\[
                 (T_P\phi)(U)\,(T_Q\phi)(V).                       \tag{1}
\]
Here $U,V$ are the initial red and blue target sets. The determinant factors of the two-chain formula are accounted for separately by the forest expansion. There is no binomial factor in the split of the $b$ labels. The aligned form is $(T_{PQ}\phi)(U)\phi(V)$.

## 2. Two inequalities

**Availability.** Coefficientwise for arbitrary disjoint targets $E,U$ and any finite list $Q$,
\[
                         A_E T_Q \phi \ \ge\ T_Q A_E \phi .          \tag{2}
\]
Allowing $Q$ to take the extra targets is no worse, in harmonic expectation, than protecting those targets until the endpoint stage. This is not a deterministic trajectory statement.

To prove this, fix $j$ and let $f=T_{Q'}w_j$ for an arbitrary remaining list $Q'$. For any finite $B$, the function $z\mapsto T_z f(B)$ is concave, vanishes at $0$ and is nondecreasing. Indeed all parking operators commute on the constant function $1$, including repetitions, by the derivative formula in the [forest note](sylvester-shaking-forest.md) (to allow surplus targets pad with left endpoint labels after the other chips, or take limits from interior starts). Also
\[
                w_j=\lim_{\varepsilon\downarrow0}
                        \varepsilon^{-j}T_\varepsilon^j1,
\]
because a start below all targets hits the least $y$ with probability $\varepsilon/y$. Thus one can dispatch the $z$-chip last. Conditionally on the preceding successes, its success probability is $\min(1,z/y_{\min})$ with $y_{\min}$ the least remaining target, or zero if none remains. This proves the claimed properties. Equivalently, on any sorted grid the same reordering follows directly from the two-chip rule: if two starts first hit different targets the two contributions commute; when they first hit the same target, the second walk continues independently from that same point against the same remaining targets, irrespective of the initial order.

Take $B=U\cup E$, and interpolate this concave function downwards using only the values at $U$ and $0$, extending constantly above the last $U$-target. At any $u\in U$ the value equals $f((U\setminus\{u\})\cup E)$ by immediate parking. The interpolation at $z$ is exactly $T_z A_E f(U)$. Hence $A_E T_z f\ge T_z A_E f$. Commuting $A_E$ through the list successively, with positivity of the preceding parking operators, proves (2).

**Endpoint submodularity.** For arbitrary disjoint sets of extra targets $E,F$,
\[
 W(U+E,V+F)+W(U+F,V+E)
 \ \ge\ W(U+E+F,V)+W(U,V+E+F)                                     \tag{3}
\]
coefficientwise, where $+$ denotes disjoint union. It suffices to prove the singleton version: for the set function $S\mapsto W(U+S,V+(E\cup F)\setminus S)$, interpreted with the complement among the extra sites only, decreasing singleton increments imply decreasing set increments by telescoping.

Index an added singleton by its $d$-value $a$, and put $\delta_a\phi(U)=\phi(U+a)-\phi(U)$. Write $u_1\ge u_2\ge\cdots$ for the ordered $d$-values of $U$, padded by zeros. Then
\[
    \delta_a\phi(U)=\sum_{j\ge0} (a-u_{j+1})_+\,w_j(U)t^{j+1}.
\]
If $a\le c$, then $\delta_a\phi(U+c)=ct\,\delta_a\phi(U)$: only prefixes containing $c$ can have a nonzero increment from the new smaller slot $a$. Therefore the difference of the two sides of (3) for $E=\{a\},F=\{c\}$ is
\[
 \delta_a\phi(U)\,[\phi(V+c)-ct\phi(V)]
 +\delta_a\phi(V)\,[\phi(U+c)-ct\phi(U)] .
\]
Both bracketed polynomials are nonnegative coefficientwise by the largest-product definition. This proves (3).

## 3. Free target bits

**Theorem.** For any finite target set $I$ and any lists $P,Q$,
\[
 \sum_{U\sqcup V=I} (T_P\phi)(U)(T_Q\phi)(V)
       \ \ge\ \sum_{U\sqcup V=I}(T_{PQ}\phi)(U)\phi(V)                \tag{4}
\]
coefficientwise. More generally, if $E$ is any fixed extra target set disjoint from $I$, then
\[
 \sum_{U\sqcup V=I} (T_Q\phi)(U+E)\phi(V)
        \ \ge\ \sum_{U\sqcup V=I}(T_Q\phi)(U)\phi(V+E).              \tag{5}
\]

First prove (5). By (2), its left-hand side is at least the sum obtained by dispatching $Q$ on $U$ only, then adding $E$ to its survivors. Thus both sides can first use exactly the same red $Q$-walks on $U$. Choose $U,V$ by independent fair bits and fix full walk trajectories through absorption, independent of all the bits. Reveal the color of a site only when it is first visited in a search for a red target. Every exposed red site is claimed and removed, and every exposed blue site stays. On a successful transcript let $F$ be the set of exposed blue sites, and let $U',V'$ be the red and blue parts of the untouched sites. Their conditional distribution is again independent fair bits, since the decision tree depends only on the already exposed values. The conditional comparison is
\[
          \mathbb E W(U'+E,V'+F)\ \ge\ \mathbb E W(U',V'+E+F).
\]
This follows immediately from (3) and symmetry of the untouched bits. Failed transcripts contribute zero.

For (4), first dispatch red $P$ on both sides. By the same transcript argument the survivors are $U',V'+E$ with $E$ the exposed blue sites, and $U',V'$ symmetric free target bits. Apply (5), interchanging the names of the free colors as needed. This proves (4), and hence the desired contribution from each orientation with no reciprocal pair.

## 4. Scope and a singleton identity

This is not a proof for arbitrary orientations. When a probed site belonging to a reciprocal pair is blue, its red mate is exposed too and need not be claimed. Thus the decision-tree argument need not leave only blue extras. The exact unresolved step is (4) for a fixed matching of disjoint consecutive pairs, with only opposite target colors allowed within each pair.

A useful identity for that problem is
\[
 ct\,T_{1/c}\phi(U)=(1+ct)\phi(U)-\phi(U+c).
\]
For a coefficient $t^{j+1}$ dispatch the right endpoint chips first: the left side gives $w_j(U)\min(c,u_{j+1})$, as does the right. Consequently changing the color of a single interior label equals, after multiplication by $ct$, changing the color of an extra target of $d$-value $c$ in the opposite direction. Target values here may be repeated by continuity. In particular for fixed red $P$ already dispatched, the gain from making the next mark blue rather than red is exactly the expectation of the endpoint insertion difference $W(U+c,V)-W(U,V+c)$ on the surviving sets, divided by $ct$.

The [singleton companion](sylvester-shaking-singleton.md) handles reciprocal pairs when one interior list has only one mark.
