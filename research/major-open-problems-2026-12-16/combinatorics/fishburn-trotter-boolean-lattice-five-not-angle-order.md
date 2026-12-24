# The five-generator Boolean lattice is not an angle order

**Research draft, 19 December 2026.** The Boolean lattice \(2^{[n]}\) has a representation by inclusion of planar angular regions if and only if \(n\le4\). In particular the single 32-point lattice \(2^{[5]}\) is not an angle order.

This answers the literal first question of §6 in [Fishburn–Trotter, *Angle Orders*, Order **1** (1985), 333–343, pp. 342–343](https://trotter.math.gatech.edu/papers/52.pdf#page=10). We use their definition: a closed angular region consists of the rays swept from one bounding ray to the other, from a common apex; apertures less than, equal to, and greater than \(\pi\) are allowed. The comparison is proper set inclusion. Their Theorem 1 already gives representability in order dimension at most four, including \(2^{[n]}\) for \(n\le4\). Existence of **some** dimension-five non-angle order is also prior; the authors' [1999 survey, §5, p. 173](https://trotter.math.gatech.edu/papers/106.pdf#page=7) recalls a 64-point example using two copies of \(2^{[5]}\), as well as the general degrees-of-freedom proof. No source found in a targeted search resolves the specific single-lattice question. We do not assert the minimum cardinality of an arbitrary non-angle order.

## 1. Common directions, witnesses, and a chord test

Suppose \(S\mapsto A_S\) represents \(2^{[5]}\). For each \(i\) let \(\bar i=[5]\setminus\{i\}\), and choose
\[
 p_i\in\operatorname{int} A_{\{i\}}\setminus A_{\bar i}.
\]
If proper inclusion permits equal regions for some incomparable labels, equality is nevertheless impossible for this pair: for \(j\ne i\), \(A_{\{j\}}\subsetneq A_{\bar i}=A_{\{i\}}\) would order two distinct atoms. This choice is possible because \(A_{\{i\}}\not\subseteq A_{\bar i}\), the latter is closed, and an angular region is the closure of its interior. In particular these choices range over nonempty open sets. We have
\[
 i\in S\ \Longrightarrow\ p_i\in A_S,\qquad
 i\notin S\ \Longrightarrow\ p_i\notin A_S.                       \tag{1}
\]
The entire angular region \(A_{\{i\}}\) is included in \(A_S\) in the first case, and \(A_{\bar i}^c\) is excluded in the second.

Choose a direction strictly inside the angular directions of \(A_\varnothing\), and a direction strictly outside those of \(A_{[5]}\), with the two directions linearly independent. Such choices exist because both corresponding open arcs are nonempty. Use those directions as east and north, respectively, by an invertible linear change of coordinates. It preserves angular regions, inclusion, and the distinction between strictly convex-aperture regions, half-planes, and reflex regions; one may equivalently use the new coordinates as oblique affine coordinates. Write \(p_i=(x_i,y_i)\), choosing witnesses with distinct \(x_i\).

A region of aperture at most \(\pi\) is convex and is an intersection of two closed half-planes, or just one for a half-plane. Each defining half-plane has east as a recession direction, since the area's directional arc contains the chosen east direction in its interior. A region of aperture greater than \(\pi\) is a union of two closed half-planes. Each of these strictly excludes the north direction: north is strictly outside the directional arc of the entire top region and hence strictly outside that of every constituent half-plane in the union. Thus such a reflex region, in these coordinates, is
\[
 \{(x,y):y\le \max(\ell_1(x),\ell_2(x))\}                         \tag{2}
\]
for affine functions \(\ell_1,\ell_2\). In particular it contains the south ray from every one of its points. Also, for any coatom of aperture at least \(\pi\), its open complement is a convex wedge or open half-plane containing the north ray from every one of its points.

Here is the useful chord test. Let \(x_i<x_j<x_k\), with \(i,k\in S\), \(j\notin S\), and the coatom \(A_{\bar j}\) of aperture at least \(\pi\). If \(A_S\) is convex, then
\[
 y_j > \text{height at }x_j\text{ of the segment }p_i p_k.        \tag{3}
\]
Indeed \(A_S\) contains the segment. If the atom \(A_{\{i\}}\) is convex, \(A_S\) also contains the east ray from \(p_i\). Since \(i\ne j\), this ray belongs to \(A_{\bar j}\), so is disjoint from the north ray from \(p_j\) in \(A_{\bar j}^c\). Thus \(y_i<y_j\). The point \((x_j,y_i)\) and the chord point are both in \(A_S\), giving the conclusion by convexity and exclusion of \(p_j\). If \(A_{\{i\}}\) is reflex, its south ray from \(p_i\) is contained in \(A_S\). Joining that ray to \(p_k\) gives the whole downward vertical ray starting at the chord point above \(x_j\), giving the conclusion again.

The counterpart for a reflex \(A_S\) does not require the coatom hypothesis: when \(x_i<x_j<x_k\), with \(i,k\notin S\) and \(j\in S\), (1) and convexity of the upper graph in (2) give
\[
 y_j < \text{height at }x_j\text{ of }p_i p_k.                    \tag{4}
\]
Indeed its graph lies strictly below both excluded endpoint heights, and is at least as high as the included middle point.

## 2. All coatoms of aperture at least \(\pi\) are impossible

Relabel so \(x_1<\cdots<x_5\), and write \(E=\{2,4\}\) and \(O=\{1,3,5\}\).

If \(y_3\) is on or below the chord \(p_2p_4\), (3) rules out a convex \(A_E\). Hence \(A_E\) is reflex, and (4) makes each point indexed in \(E\) strictly below the chord of every two bracketing points indexed in \(O\). This rules out a convex \(A_O\) by (3). It also rules out a reflex \(A_O\): one of the two lines in (2) must cover two of its three included points (height at least their \(y\)-values). At an intervening point of \(E\), that line is at least the chord height, so cannot exclude the point below the chord. This is a contradiction.

If \(y_3\) is strictly above \(p_2p_4\), (4) rules out a reflex \(A_O\). Thus \(A_O\) is convex, and (3) makes the points in \(E\) strictly **above** every bracketing chord of points in \(O\). In particular (4) rules out a reflex \(A_E\). Consider its convex defining half-planes. At least one strictly excludes the north direction, since otherwise north would be a recession direction of their intersection. Call a half-plane that strictly excludes north an upper half-plane: it has form \(y\le\ell(x)\).

If two upper half-planes define \(A_E\), one of their lines must exclude two of its three excluded points. That line is strictly below both excluded heights and thus below their chord at an intervening point of \(E\), whose height is strictly above the chord. This contradicts inclusion of the intervening point. A single upper half-plane is ruled out by the same reasoning.

Otherwise the second defining half-plane contains the north direction weakly. It also contains east as a recession direction. It contains both \(p_3\) and \(p_5\), as follows. If \(A_{\{2\}}\) is convex, its east ray and each of the north rays from \(p_3,p_5\) are disjoint, giving \(y_3,y_5>y_2\). Both points then lie northeast of the included \(p_2\), so lie in this half-plane. If \(A_{\{2\}}\) is reflex, \(A_E\) contains its south ray from \(p_2\), so this half-plane also contains south as a recession direction. It is a vertical half-plane containing all points to the right of \(p_2\). Again both points lie in it. The unique upper line must therefore exclude \(p_3,p_5\), impossible because \(p_4\) is included and lies strictly above their chord. This exhausts the all-coatom case.

## 3. Duality and the only remaining aperture pattern

The closed complement of an angular region is again an angular region, and taking closed complements reverses proper inclusion (taking it twice recovers the original closed region). Thus by Boolean duality the case of all atoms having aperture at most \(\pi\) is impossible by §2.

In the remaining case, there is a reflex atom and a coatom of aperture strictly less than \(\pi\). The coatom cannot contain the reflex atom, since directional arcs increase under inclusion. Hence their indices are complementary, say the atom is \(\{a\}\) and the coatom is \(\bar a\). Every other atom lies in that little coatom and every other coatom contains the reflex atom. In particular the other four coatoms have aperture greater than \(\pi\). Choose any three of the other indices, \(i,j,k\), in increasing \(x\)-order. The set \(A_{\{i,k\}}\) lies in \(A_{\bar a}\), so is convex, and (3) forces \(p_j\) strictly above \(p_ip_k\). The set \(A_{\{a,j\}}\) contains the reflex atom, so is reflex; (4) forces \(p_j\) strictly below the same chord. This final contradiction proves the assertion for \(n=5\), and induced restriction proves it for all \(n\ge5\).
