# The quintic for binary rank seven with two disjoint triangles

4 December 2026. Working proof with no ground-set cutoff, and no restriction on 4-circuits. Together with the one-triangle and shared-two-triangle drafts, this covers $`g_5`$ for simple binary rank-seven matroids with **at most two triangles**. Rank seven with three or more triangles is not settled by this argument.

**Theorem.** Let $`P`$ be 3-connected binary rank seven with precisely two disjoint triangles $`T_1,T_2`$. There is $`p\in T_1`$ for which

```math
\Delta_5(P,p)=g_5(P)-g_5(P-p)-g_5(P/p)\ge0.
```

Then $`g_5(P)\ge0`$ by the one-triangle rank-seven and rank-six quintic drafts. The standard sum reductions used in the one-triangle proof also cover simple inputs with lower connectivity.

## Geometry and the two kinds of old hub

Primal representations are over $`\mathbf F_2`$. In the marked expansion use $`M=P^*, N=M-p, Q=P/p=N^*`$. The only parallel pair of $`Q`$ is $`D=T_1-p`$. The restriction of $`Q`$ to $`T_2`$ is a circuit, since $`p\notin\mathrm{span}_P(T_2)`$. Thus $`T_2`$ is a global three-point cocircuit of $`N`$.

An old positive disconnected terminal has three components; by the size bound and the same enumeration as in the [no-4-circuit marked draft](speyer-rank-seven-disjoint-two-triangles-no-four-at-mark-2026-12-04.md), the sole surviving old profile is $`D+B+C`$: a rank-one pair, a simple triangle $`B`$, and a six-point rank-three $`K_4`$, $`C`$, all rank-additive in $`Q`$. Here and below sizes refer to actual points, not chosen representatives of parallel elements.

Every triangle of $`Q|C`$ lifts in $`P`$ to a triple summing either zero or $`p`$. In $`K_4`$ the four triangles have XOR sum zero as edge sets, since each edge occurs twice. Thus the number of triples summing $`p`$ is even. At most one triple can sum zero (the only triangle of $`P`$ not through $`p`$ is $`T_2`$), so all four sums are $`p`$. Therefore $`C+p`$ in $`P`$ is a Fano-dual punctured cube through $`p`$, by the basis-lift calculation of the single-triangle classification. The old triangle $`B`$ either lifts to a 4-circuit through $`p`$ (call this a pure hub), or is the actual $`T_2`$ (an impure hub). The old signed top of either is 1.

## Choose a mark with no cube, and kill its pure hubs with high scores

Let $`U=\mathrm{span}(T_1)`$. Projection of points outside $`T_1`$ into the quotient by $`U`$ is injective: two distinct such points in one coset would give an extra triangle meeting $`T_1`$. If three projected points are a line, their actual sum, its defect, is either zero (only for $`T_2`$) or a point of $`T_1`$.

At least one point of $`T_1`$ lies in no full affine cube. This extends the [three-cube obstruction](speyer-rank-seven-single-triangle-three-cube-obstruction-2026-12-04.md) by counting the possible genuine triangle. Indeed, suppose each mark $`p_i`$ has a cube and let $`\ell_i`$ be its linear direction lift from a dimension-three quotient space. That lift is injective modulo $`U`$, since a nonzero cube difference would create several extra triangles if it were in $`U`$. The map $`(x_1,x_2,x_3)\mapsto \sum_i\ell_i(x_i)`$ has kernel of dimension at least two in rank seven. A nonzero kernel tuple must use all three entries (one is impossible by injectivity; two would contradict injectivity of the projected outside points). Its three distinct lifted vertices sum zero, so must be $`T_2`$. But each cube contains at most one point of $`T_2`$: two points of $`T_2`$ in a cube have a difference realized by four vertex pairs, giving multiple triangles through the third point. Thus at most one tuple can yield $`T_2`$, whereas the kernel has at least three nonzero tuples.

Pick $`p`$ outside every full cube. If this mark has no pure hubs, keep it. Otherwise if neither of the other points of $`T_1`$ has a cube or a pure hub, choose one of those points instead; then no cube or pure hub remains at the chosen mark. In the remaining situation there is another mark $`q\ne p`$ with a cube or a pure hub. Either supplies a projected line of defect $`q`$ **avoiding $`T_2`$**. For a cube, choose a line among its seven directions avoiding the at most one $`T_2`$-vertex. For a pure hub, the six-point $`K_4`$ directions of its punctured cube give four projected lines, each of defect $`q`$. At most one point of $`T_2`$ is in that punctured cube (a difference direction still has at least three pairs), and at most two of the four lines go through a given point, so one line avoids $`T_2`$.

Give the three lifted vertices $`x,y,z`$ of this line the respective highest scores in $`N`$. The old pure hub's independent terminal cannot be live. If the first or second highest point is missing from its exterior, the high-prefix lemma kills it, because the exterior is coloop-free. If both are present, neither is in $`D`$. They cannot both be in $`B`$: the third of $`B`$ would project modulo $`U`$ to $`z`$'s image, hence would equal $`z`$, but a pure $`B`$ has defect $`p`$, not $`q`$. Thus the first two are simultaneously removable (separate components, or in $`K_4`$, whose cocircuits have size at least three). The third cannot be in $`B+C`$, since the three-point sum in $`Q`$ is the nonzero $`D`$-direction and $`D`$ is rank-additive with $`B+C`$. The high-prefix coloop lemma kills that exterior as well. This works with all of $`T_2`$ available for very low scores, because the selected line avoids $`T_2`$.

## The losses remaining at this mark

By the [ordinary disjoint-triangle classification](speyer-rank-seven-disjoint-two-triangles-preferred-cocircuit-2026-12-04.md), the only triangle-free new negative terminal is the spanning cube-plus-4-circuit. It cannot be affected by a lower insertion (the terminal would be dependent). If $`p`$ is exterior the only possible cube loss has $`p`$ in its cube, excluded by the choice of mark; the parallel rank-one four-circuit shore's top is unchanged. For a negative terminal with $`T_1`$ as a rank-two primal component, its top stays one at deletion and the other terminal component stays unchanged. All new losses are therefore those with $`T_2`$ as a rank-two primal component, and have one of the following forms.
- **Upper**: $`p`$ is in the other original exterior shore $`B'`$, of rank four on seven/eight points or rank five on nine points. The rank-four eight-point possibility would give a full cube through $`p`$, so is excluded. Its loss is the increase from the old **signed** other-shore top to the new connected top, with lower ordinary factors unchanged; in the rank-four seven-point case its lower intervals are singletons and one rank-two triangle, in the rank-five case all singletons.
- **Lower**: $`p`$ enters the rank-two interval of a new exterior $`T_2+C'`$, with $`C'`$ rank-four Fano-dual on seven points, changing the ordinary factor from zero to one. For the eight-point other shore the lower intervals have rank one and their ordinary factors do not change; the spanning cases cannot be dependent.

An old-positive loss still possible is an **impure hub**, with $`B=T_2`$. Its new exterior is the direct sum of $`T_2`$ and the parallel connection of $`T_1`$ with the lifted $`C+p`$. The latter has polynomial of degree three by the parallel connection rule, hence the new degree-five terminal top is zero. Its old signed top was one. Old connected positive terminals cannot lose when the new terminal is nonnegative, by spanning connected monotonicity.

## Pay every remaining source by the same low cocircuit $`T_2`$

Set $`T_2`$'s scores very low, and promote the three points together by the [low-cocircuit copying rule](speyer-rank-seven-disjoint-two-triangles-preferred-cocircuit-2026-12-04.md) in the old geometry $`N`$. The chosen high core scores stay fixed. All these exteriors have $`T_2`$ as a separate parallel rank-one dual component, also in $`N/F`$, hence the appropriate first-attachment receiver exists. The geometry is copied without decreasing weight, with the same low scores for every sender.

- An upper loss retains the other upper shore $`B'`$. Since $`B'`$ is connected and contains $`p`$, the mark stays exterior after promotion. The source ordinary factor is one at each interval; the promoted interval has positive factor at least one by the ordinary three-point promotion capacity (the original interval is a singleton or rank-two triangle). The gain of the other shore's terminal top thus pays the loss.
- For a lower loss, the mark stays in its original entry interval after promotion, as in the [no-4-circuit proof](speyer-rank-seven-disjoint-two-triangles-no-four-at-mark-2026-12-04.md). That rank-additivity argument does not use any girth at $`p`$: once the cocircuit attaches in $`N`$, rank additivity of $`T_2`$ in the primal $`Q`$ means a relation for $`p`$ in an earlier primal complement cannot rely nontrivially on $`T_2`$. If mark and promotion occur separately, the zero-to-one local gain survives. If they occur together, the old enlarged ordinary factor is at most one by the balanced top criterion; if a promoted pair is parallel it is zero, while otherwise the new saturated atom has rank at least two. The resulting gain is at least one and the upper top is three.
- An impure hub has an independent terminal. The promotion of $`T_2`$ enlarges one singleton, with ordinary top one. Its old upper, the pair $`D`$ and $`K_4`$, has signed top $`-1`$, while the new upper is the parallel connection of $`T_1`$ with $`C+p`$, of degree three and therefore zero rank-four top. The marked gain of one pays this loss.

The fixed promoted $`T_2`$ reconstructs the source from the receiver, so assignments cannot reuse a receiving flag with a different lower prefix. Upper rank-four, lower, and upper rank-five receivers have exterior sizes six, seven and eight respectively. The impure hub receiver also has exterior size eight, but its original $`B'=T_1`$ parallel connected to $`C+p`$ has rank-four top zero, so it cannot be a new negative upper rank-five loss. In particular these uses do not overlap. This completes the proof.

For very small $`n`$, the same degree bound and top monotonicity cover $`n\le12`$, where the positive lower-flag model is unnecessary.

## Limitation of this approach

The choice of a cube-free mark exploits exactly two triangles: outside the marked triangle the projection is injective, and the linear three-cube argument has room for only the one permitted extra triangle. With more triangles there can be other old-positive component profiles, noninjective projections, and several terminal cocircuits whose low-score copying must be made compatible. No arbitrary-rank or all-binary rank-seven conclusion follows here.

## Replay fixture with a genuinely needed defect line

For the 25-point 3-connected example

```math
(1,2,3,4,8,12,16,26,31,32,38,47,59,61,64,75,77,83,86,92,99,105,108,116,127),
```

the three marks in $`T_1=(1,2,3)`$ have respectively 6, 30 and 4 pure hubs, so just choosing a pure-hub-free mark does not work. The cube-free mark 1 uses the defect-2 line with lifts $`(31,32,61)`$, whose sum is 2. That high triple excludes all six pure hubs; one impure hub is paid by promoting the other triangle $`T_2=(4,8,12)`$. The companion replay checks the candidate hubs, the rank-seven geometry and the high-prefix choices. A separate exact 20-point example has two upper losses and eight potential lower supports at a mark on no 4-circuit, exercising the other payment cases.
