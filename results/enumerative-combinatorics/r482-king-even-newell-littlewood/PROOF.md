# Multiplicity one for even-total Newell–Littlewood stretches

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r482.md). This is not peer review or formal verification.

Proposed proof. See the [scope and literature review](../../../review/reports/r482.md).

For partitions $\lambda,\mu,\nu$ put
$$
 N(\lambda,\mu,\nu)=\sum_{\alpha,\beta,\gamma}
 c^\lambda_{\alpha\beta}c^\mu_{\beta\gamma}c^\nu_{\gamma\alpha},
 \qquad N(t)=N(t\lambda,t\mu,t\nu),
$$
where $c$ is the Littlewood–Richardson coefficient.

**Theorem.** If $N(1)>0$ and $N(2)=1$, then $N(t)=1$ for every positive integer $t$. In particular, for $|\lambda|+|\mu|+|\nu|$ even,
$$
 N(2)=1\quad\Longleftrightarrow\quad
 N(t)=1\ \text{for all integers }t\ge1 .
$$
The second assertion uses [Jaewon Min, Theorem 1.2](https://arxiv.org/pdf/2409.00233#page=2) for positivity. This gives [R. C. King, *Stretched Newell–Littlewood coefficients*, Conjecture 1.1 E(ii)](https://www.numdam.org/item/10.5802/alco.186.pdf#page=4), not a new saturation theorem. It does not assume that multiplicity one at the first stretch alone suffices. The odd-total O(ii) is not asserted here.

The argument uses the hive rule, flatspaces and canonical routing of [Bürgisser and Ikenmeyer, *Deciding positivity of Littlewood–Richardson coefficients*](https://arxiv.org/pdf/1204.2484) (BI below). Our shortest-cycle argument adapts their Theorem 3.11: the crucial restriction is that the cycle must survive projection from the double cover. Min's proof of saturation uses Möbius honeycombs. We use scalar hives and only impose rhombus inequalities inside each triangle.

## 1. The cylinder

Fix a common side length $n\ge2$ large enough for the three partitions, padding with zeros. Each partition occurring internally in a nonzero summand is contained in an outer one. Use the ordinary hive rule [BI, Proposition 2.7](https://arxiv.org/pdf/1204.2484#page=8). In a triangular grid with corners $X,Y,Z$ in cyclic order the slopes (consecutive height increments) from $X$ to $Y$, $Y$ to $Z$, $X$ to $Z$ are respectively the two inputs and the output. One fixes an additive constant. For an internal unit edge $xy$ with incident triangles $xya,xyb$ the slack of heights $h$ is
$$
 s_{xy}(h)=h(x)+h(y)-h(a)-h(b)\ge0.
$$
These inequalities express concavity of the piecewise affine interpolation. In particular the slopes along each straight side are weakly decreasing. We impose nonnegativity too on each input side, giving a partition when the slopes are integral.

Take three such triangles, outputs $\lambda,\mu,\nu$ in order. In the cyclic list identify the side $YZ$ of each triangle with $XY$ of the next in the **given** directions. Require matching increments there, not common absolute heights. These shared sides are called seams. Thus $N(1)$ is the number of integral systems of hives. Their underlying strip is a Möbius band. To see the double cover explicitly, take six triangles glued by the same rule, with the outputs repeated twice. They form an annulus tiled by alternating up and down triangles: along the straight infinite strip one puts successive large triangles on opposite sides of their shared edge in a zigzag and takes the quotient by translation by six triangles. The shift $\tau$ by three is a fixed-point-free, orientation reversing involution, interchanging the two boundary circles. The cover of each original triangle consists of two copies; each such copy is an embedded closed disk. We impose **no** rhombus condition across a seam.

Fix an integral system $h$ at stretch 1, lifted to six triangles. A different integral system at some stretch $k$, minus $kh$, gives an integral variation $d$ on the cover. It can be taken to be an ordinary vertex function, zero on both boundary circles and invariant under $\tau$. Indeed the three input sizes are fixed by their pairwise sums, the three output sizes. Thus the height variation at all three corners in each triangle can be set to zero and the seam values then agree. On all internal edges with $s_e(h)=0$ one has $s_e(d)\ge0$, and along seams where the input slope vanishes its variation is nonnegative.

If all seam variations vanish, each single triangle is rigid: doubling integral systems at stretch 1 is injective, so there is just one such system; each of its three LR coefficients must equal one. The ordinary Fulton theorem [BI, Corollary 3.14](https://arxiv.org/pdf/1204.2484#page=11) therefore precludes a different filling with those stretched boundary values. Hence we may suppose some seam has a nonzero variation.

## 2. A directed cycle that survives projection

Use the dual graph of unit triangles in the annulus: its edges cross the shared unit edges, including seam edges, but not the exterior boundary. We call an edge of the primal grid *flat* if it is internal to a large triangle and $s_e(h)=0$; the remaining edges, including seams, are not flat.

Direct a crossing to have the higher value of $d$ on its left, omitting zero differences. The magnitude of the flow is the absolute difference. This is a circulation by telescoping around triangles. It reverses under $\tau$. At a unit triangle a walk with no immediate reversal can turn left ($L$, the common primal corner is on its left) or right ($R$). Impose two local rules:

1. At $L$ the unused side of the unit triangle is not flat.
2. A pair $RR$ cannot cross a flat edge between the two turns.

We first obtain a nonempty closed walk satisfying the two rules and crossing every nonflat edge it uses in the direction prescribed by $d$. Crossings of flat edges need not agree with $d$.

For completeness, here is the application of the [BI canonical turnpath theorem, §6.1, Lemma 6.3 and Theorem 6.6](https://arxiv.org/pdf/1204.2484#page=22). Within each of the six triangles take the maximal domains of affinity of $h$, i.e. components of unit triangles joined through flat edges. They are convex lattice polygons, since a supporting affine function meets a concave function on a convex set. Sides match in their entirety, including across seams. To see this, let $p,x,q$ be consecutive collinear vertices in a straight side of one piece; write $p,u,v,q$ for the successive neighbors of $x$ in the opposite half-fan. If this is an internal side the opposite half-fan exists in the same large triangle; if it is a seam take it in the other triangle. Then
$
 0=(h(x)-h(p))-(h(q)-h(x))
   =s_{xu}(h)+s_{xv}(h),
$
since the terms at $u,v$ cancel and the two slopes agree even when read across a seam. Both terms are nonnegative. Hence all three opposite triangles of the half-fan belong to one affine piece. This prevents an opposite subdivision at any interior vertex of that side. Moreover an internal side edge cannot be crossed by a single opposite piece, since that edge is nonflat. Thus the shared interval lies in a straight side of the opposite piece. Apply the same argument in reverse to rule out any longer opposite side. At a seam both sides already lie on the boundaries of their large triangles, so the last two statements there are immediate from the same half-fan calculation. On the exterior boundary no matching is required.

On each piece $D$, $d$ is a hive by the flat inequalities. In clockwise order along each side the signed inward fluxes are its consecutive increments, hence nonincreasing. The cited theorem supplies a multiset of canonical dual paths inside $D$ with the following endpoints. On each side the number entering is the sum of positive inward fluxes, and the number leaving is the sum of absolute values of negative ones. All entries use the first unit of that side in clockwise order and all exits the last. These are [BI, Section 4.2 and Definitions 6.4–6.5](https://arxiv.org/pdf/1204.2484#page=15), with the midpoint vertices of dual edges suppressed. In particular a used entry or exit has the required sign of $d$. The paths obey the two rules: the canonical paths alternate turns except for successive left turns around obtuse corners, and any left turn has unused side on the border of $D$. This is the local version of BI Lemma 6.3. No orientation choice on the Möbius band is needed: all pieces use one orientation of the cover.

Pair paths at shared sides, since exits on one side match entries on the other in count and position. No path crosses the exterior boundary. The new joins are across nonflat edges, so preserve the two rules. There is at least one walk since a seam variation is nonzero.

Choose a shortest nonempty closed walk satisfying those rules and the nonflat direction condition. We claim it is simple.

* If a directed edge occurs twice, split at its two occurrences, swapping continuations. At least one of the two shorter closed walks obeys both rules. Indeed each changed junction is across the repeated edge. If both junctions are forbidden they are both $RR$ across a flat edge, which would also have forbidden the original junctions.
* If the same edge is crossed in opposite directions it must be flat. Consider two turns in a triangle, one ending and one starting at this edge and using different other sides. They have the same handedness. In the $LL$ case bypass the excursion by a single right turn between the other sides. Both of those sides are nonflat by rule 1, so this is allowed, giving a shorter closed walk. In the $RR$ case both turns at the other end of the repeated crossing must be left by rule 2. They necessarily use different other sides, so the previous shortcut applies there. If the two turns just retrace the same pair of sides in reverse, extend the repeated portion in opposite directions until the other sides differ. This must happen: otherwise the two traversals meet in the middle of the finite segment as either an edge equal to its own reverse or an immediate reversal.
* Two visits to the same triangle would repeat some undirected edge because the degree is at most three.

This simple directed cycle is **not fixed as a directed cycle by $\tau$**. If it uses a nonflat edge, the required direction at its mate is reversed. If it uses only flat edges, it stays within one triangle of the six and is disjoint from its mate.

## 3. Preserving and shortening cycles

A simple dual cycle $C$ separates the annulus. Set $\chi_C=1$ on the primal vertices on its left, zero on its right. It is constant on each boundary component, possibly with different constants. Its crossed edges are exactly those with distinct endpoint values. The directed cycle is fixed by $\tau$ precisely when
$$
 \chi_C+\chi_C\circ\tau\quad\text{is constant}.
 \tag{1}
$$
Indeed reversal of the orientation of the surface exchanges left and right. Equivalently (1) says that the directed gradients agree under this reversal.

Call $C$ preserving if $s_e(\chi_C)\ge0$ for each flat edge, and its increments in the prescribed input direction are nonnegative on zero-slope seams (that is, on the individual seam edges where the slope is zero). The two local rules in §2 ensure the first condition. If the two ends of a flat edge are both zero, an adjacent 1 on an acute corner would give a left turn omitting that edge. If the ends are unequal, a negative slack requires both acute corners to be 1, giving $RR$ across the edge. The remaining case is automatic. The nonflat sign rule implies the seam condition. Thus §2 has produced a preserving cycle that is not fixed by $\tau$.

Now minimize length among **all** such simple preserving nonfixed cycles, dropping the requirement of agreement with $d$. Write $\chi=\chi_C$. We show that $h+\chi$ is feasible on the six triangles. Seams of positive slope cannot go negative, and the only possible negative slack is at an internal edge $e=xy$ where
$$
 s_e(h)=1,\qquad \chi(x)=\chi(y)=0,\qquad \chi(a)=\chi(b)=1 .
 \tag{2}
$$
Call this a bad edge. Our argument adapts [BI, Theorem 3.11](https://arxiv.org/pdf/1204.2484#page=10) to this minimization.

At a bad edge the cycle visits the two adjacent triangles by disjoint turns around $a,b$. The unused dual edge across $xy$ is a chord. Split $C$ along this chord, using it in opposite directions, to obtain two strictly shorter simple directed cycles $C_x,C_y$. The piece $C_x$ retains the crossings at $xa,xb$; the piece $C_y$ retains those at $ya,yb$. Their directed flows add to the original, so their indicators add to $\chi$ up to a constant. Each seam crossing is inherited, hence the seam conditions persist.

**Neither piece is preserving.** Otherwise it must be fixed by $\tau$ by minimality. Its indicator then has zero slack on every flat edge: the slacks at mates are opposites by (1), and both nonnegative. Likewise every increment at a zero-slope seam edge is zero. By subtraction, the other piece is therefore preserving too. By minimality both would satisfy (1), impossible for their sum.

Consequently a bad edge forces another bad edge at **each** endpoint. Here are the details at $x$. The four crossed sides in (2) and the internal diagonal show that each endpoint is an interior vertex: a boundary vertex of the strip has only two interior incident edges. List the six neighbors of $x$ cyclically as $y,a,u,w,z,b$. In passing from $C$ to $C_x$, the only changed local turns are in the two triangles at $xy$; other retained turns are unchanged. More explicitly, for any edge other than $xy$ not incident to either of those triangles, the two adjacent triangle turns, if both present, are unchanged whenever that edge is crossed, and an isolated left turn with unused flat edge cannot be created. A left turn there would already have forced negative slack in $C$, since binary heights agree at the unused edge. Thus failure is possible only at $xa$ or $xb$: at $ya,yb$ the new cycle omits the edge in a right turn (isolating $x$), so no negative contribution is created there. Equivalently, these checks follow from the two patterns of negative slack in §3 above.

By symmetry assume $xa$ is flat and fails for $C_x$. In this piece the values at $x,y,a$ are $0,1,1$, so failure requires value 1 at $u$. That value is unchanged from $\chi(u)$ because the crossing of $xa$ and its other incident triangle are retained. Write $s=s(h)$. The hexagon identity gives
$$
 s_{xw}+s_{xz}=s_{xy}+s_{xa}=1.
$$
All four edges here are internal to the large triangles: the two opposite rays to $xy,xa$ cannot be seams since seams through an interior vertex, if present, are straight. The identity follows by adding the two slack expressions on either side; at a seam we can translate the two local height functions to agree along it. Thus one of $xw,xz$ is flat. If $xw$ is flat then
$$
 0\le s_{xw}(\chi)=\chi(w)-1-\chi(z)
$$
forces $\chi(w)=1,\chi(z)=0$, making $xz$ bad. If $xz$ is flat, $\chi(z)=1,\chi(w)=0$ and $xw$ is bad.

The finite graph of bad primal edges would therefore contain a simple cycle. Such a cycle separates the annulus. The dual cycle $C$ avoids it, since no bad edge is crossed. Yet at any of its edges $C$ visits the adjacent triangles on both sides by (2), which is impossible. This proves feasibility of $h+\chi$.

## 4. Descent

Add the two copies of the perturbed system over each original triangle. The result has integral heights up to choice of constants, and is feasible for the doubled data since the hive and seam inequalities add. Its variation from $2h$ is $\chi+\chi\circ\tau$, constant on the exterior boundary but not constant throughout by (1). Hence it is a second integral solution at stretch 2, contradicting $N(2)=1$. There was no different system at any stretch. Scaling $h$ gives existence at every stretch, proving the theorem.
