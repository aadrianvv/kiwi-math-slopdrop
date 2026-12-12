> **ID:** `Wave 14.2` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2025
> **Target / Source:** [Tevet, Fermat spiral limits, §4](https://doi.org/10.2140/cnt.2025.14.239)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_fermat_spiral_limits.py`](checks/replay_fermat_spiral_limits.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Tevet (Combinatorics and Number Theory 14 (2025) 239–249; arXiv:2506.22863v2) Thms. 1–2 for the closed-subgroup structure and the badly-approximable lattice family, and Akiyama (2020) for the Delone property; retained scope answers Tevet's two "Further Questions": classification for every irrational angle (covolume-π lattices or lines, so no Z × R), and realization of every covolume-π lattice by some badly approximable angle.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-14-2.md)

---

# The escaping local limits of every Fermat spiral

**Source and scope.** [Yohay Ailon Tevet, Chabauty Limits of Fermat Spirals (2025), Further Questions](https://arxiv.org/html/2506.22863#S4), [journal: Combinatorics and Number Theory 14 (2025), no. 3–4, 239–249](https://doi.org/10.2140/cnt.2025.14.239). This draft classifies the non-badly-approximable irrational case, answers the universal realization question for badly approximable angles, and rules out the conjectured additional type $`\mathbb Z\times\mathbb R`$. Count these as one source/slot. Tevet proves that nonempty escaping limits are cosets of closed subgroups and determines the badly approximable lattice family; neither that prior result nor the consequence about dense forests is claimed here. Initial searches found the source and related work, not a matching answer to either final question.

## Definitions and source questions

Closed subsets of $`\mathbb R^2`$ carry the Chabauty–Fell topology (Tevet's metric: $`F_j\to F`$ iff on every ball $`B_R(0)`$ the sets agree up to $`\varepsilon_j\to0`$ in both directions). An *escaping limit* (Tevet: *Chabauty limit*) of $`X`$ is a limit of translates $`X-t_j`$ with $`|t_j|\to\infty`$. An irrational $`\alpha`$ is *badly approximable* (BA) if its continued-fraction digits are bounded.

Tevet, *Further Questions* (the unnumbered closing section, after §4): "the question whether every lattice with co-volume $`\pi`$ is achieved as a Chabauty limit of some Fermat spiral with badly-approximable angle difference remains", and "what are the Chabauty limits of Fermat spirals with irrational angle difference that is not badly-approximable. As noted above, the author conjectures that the limits are isomorphic to $`\emptyset`$, $`\mathbb R`$, $`\mathbb Z^2`$, and $`\mathbb Z\times\mathbb R`$ … and in particular do the lattices also have co-volume $`\pi`$." The theorem below answers both (and shows that $`\mathbb Z\times\mathbb R`$ does not occur).

## Results

For $`X_\alpha=\{\sqrt n\,e^{2\pi i\alpha n}: n\ge1\}`$ and $`r>0`$, put

```math
L_\alpha(r)=\{(q/(2r),\,2\pi r(\alpha q-p)):\ p,q\in\mathbb Z\}.
```

It is a lattice of covolume $`\pi`$. For any irrational $`\alpha`$, the nonempty escaping limits of $`X_\alpha`$ are exactly all translates and rotations of the accumulation points of $`L_\alpha(r)`$ as $`r\to\infty`$. Each such point is either a lattice of covolume $`\pi`$ or a line. If $`\alpha`$ is badly approximable, only the lattice case occurs and the empty set is not a limit. If $`\alpha`$ is not badly approximable, the empty set, every affine line, and at least one lattice of covolume $`\pi`$ occur. The exact possible lattice shapes for any fixed irrational are specified by the diagonal-orbit accumulation rule above. No single point, discrete line, $`\mathbb Z\times\mathbb R`$, or full plane occurs. For rational $`\alpha`$ the only limits are the empty set and lines parallel to one of the finitely many spiral rays.

Finally **every planar lattice of covolume $`\pi`$ occurs for a suitably chosen badly approximable $`\alpha`$**.

## Uniform linearization in every bounded window

Write $`r=\sqrt n`$ and rotate centered differences by $`e^{-2\pi i\alpha n}`$. A spiral point in a fixed radius-R window about the n-th point satisfies $`q=m-n=O_R(r)`$ by the radial inequality, and the principal angular difference $`\delta=2\pi(\alpha q-p)`$ is $`O_R(1/r)`$ by the chord-length identity (the two radii are comparable). Conversely, a point in the radius-R window of $`L_\alpha(r)`$ supplies exactly these two bounds and yields a valid index $`m=n+q\ge1`$ for large n. Taylor expansion then gives uniformly in either bounded window

```math
\sqrt{n+q}\,e^{i\delta}-\sqrt n
= q/(2r)+i r\delta+O_R(1/r).
```

In each direction the nearby point can lie just outside the original window, which is harmless for Fell convergence by using the enlarged window R+1 first. This direct two-way estimate requires no lower bound for pairwise spacing, so it remains valid at cusp excursions when arbitrarily many points are present in a window.

Any escaping sequence with nonempty limit has some translated spiral points converging to a point of the limit. Center instead at those spiral points; this changes the limit only by a converging shift. Their indices tend to infinity. After passing to a subsequence their phases converge, and the two-way estimate identifies the centered limit with a rotation of a linear-lattice limit. Conversely, an accumulation along arbitrary real $`r_j\to\infty`$ can be taken at $`\sqrt{n_j}`$ by rounding $`r_j^2`$ (the relating diagonal maps tend to identity). Pass to a convergent phase subsequence. Replacing $`n_j`$ by $`n_j+b`$ for any fixed integer b changes the phase by $`2\pi\alpha b`$ and relates the underlying lattices by diagonal maps tending to identity. For irrational $`\alpha`$ these rotations are dense in the circle. The collection of escaping limits is closed by choosing a translation with displacement >j within distance 1/j of the j-th given limit. Thus all rotations, and trivially all translates, occur.

## What a sequence of fixed-area lattices can approach

Choose a shortest vector u, primitive, and a complementary basis vector v with its projection on u of magnitude ≤|u|/2. Then the perpendicular projection of v has magnitude $`\pi/|u|`$. If the shortest lengths tend to zero, pass to a limiting direction of u. On every bounded window only multiples of u remain, and those converge to the full line. If the lengths stay bounded below, they are also bounded above, either by Minkowski or by $`|v|\ge|u|`$ and the displayed projection bounds; both basis vectors are bounded. A subsequential basis limit has determinant of modulus $`\pi`$, so the Chabauty limit is its lattice. Passing to subsequences covers every possible lattice limit.

For any irrational angle, use $`r=q_j`$, where $`p_j/q_j`$ is the j-th convergent. The vectors from that convergent and the preceding one form a basis, since their integer pairs are unimodular. Their horizontal coordinates are bounded, and their vertical coordinates are bounded because $`|q_j\alpha-p_j|\le1/q_{j+1}`$ and $`|q_{j-1}\alpha-p_{j-1}|\le1/q_j`$. Hence there is a lattice subsequential limit. If $`\alpha`$ is badly approximable, the inequality $`|q|\,|\alpha q-p|\ge c>0`$ for q≠0 and the arithmetic-geometric mean applied to the two coordinate magnitudes keep shortest lengths bounded below (q=0 gives length ≥2πr); the spiral is Delone by Akiyama and therefore has no empty limit. If $`\alpha`$ is not badly approximable, take convergents with $`q|\alpha q-p|\to0`$ and choose $`r`$ so the two coordinate magnitudes of that vector agree. The length tends to zero and r tends to infinity, giving a line. To obtain the empty limit, translate farther and farther away perpendicular to that line, choosing a sufficiently late centered configuration for each fixed shift and test radius. Its emptiness on those growing test balls follows from the line limit. For rational angles the spiral consists of finitely many rays with point gaps tending to zero, and distinct rays separate at infinity; this gives exactly the stated rational limits.

## Realizing an arbitrary fixed-area lattice with a badly approximable angle

Take an arbitrary lattice of area $`\pi`$. Choose a basis (v,w), replacing w by w−Mv for a sufficiently large integer M so that $`v\cdot w<0`$ and the projection of v on w has magnitude smaller than $`|w|`$. In positively oriented coordinates with w on either the positive or negative y-axis, choose the sign of that axis alignment for which $`v_x>0`$. Then $`v_y`$ and $`w_y`$ have opposite signs; also $`|w_y|>|v_y|>0`$. Rotate the coordinate axes slightly so that $`0<w_x<v_x`$ while retaining the other strict inequalities. There is a nonempty open interval of such rotations. On a smaller interval, the two ratios

```math
\beta=w_x/v_x\in(0,1),\qquad A=-w_y/v_y>1
```

are smooth fractional-linear functions of the tangent of the rotation parameter with nonzero derivatives (the determinant of the basis is nonzero). Each is bi-Lipschitz there. By [McMullen's absolute-winning theorem](https://people.math.harvard.edu/~ctm/papers/home/text/papers/winning/winning.pdf), badly approximable reals are absolute winning, their pullbacks by these local smooth changes of coordinates are absolute winning on the interval, and the intersection is nonempty. For the local statement one may restrict to a smaller closed subinterval of nonzero length and extend each monotone bi-Lipschitz diffeomorphism of that subinterval by linear tails, with a sign flip if decreasing. Thus pick a rotation where **both** $`\beta`$ and A have bounded continued-fraction digits. Put t=v_x>0. The basis in the chosen coordinates is then determined by $`(t,\beta,A,\epsilon)`$, where $`\epsilon=\mathrm{sign}(v_y)`$:

```math
v=(t,\epsilon\,\pi/[t(A+\beta)]),\qquad
w=(\beta t,-A\epsilon\,\pi/[t(A+\beta)]).
```

Indeed the determinant of the two vectors has modulus $`\pi`$.

To realize the prescribed ratios, write $`\beta=[0;b_1,b_2,\ldots]`$ and $`A=[a_1;a_2,\ldots]`$. Form the digits of one irrational $`\alpha`$ by concatenating, for increasing j, the block $`b_j,\ldots,b_1,a_1,\ldots,a_j`$, inserting an optional digit 1 before each block to choose the parity of the central index i (the index ending with $`b_1`$). Its digits lie in a fixed finite set, so $`\alpha`$ is badly approximable. At the centers i the backward and forward endpoint values

```math
\beta_i=q_{i-1}/q_i=[0;c_i,c_{i-1},\ldots,c_1],\qquad
A_i=[c_{i+1};c_{i+2},\ldots]
```

converge to $`\beta,A`$ since their first j digits agree. Standard convergent identities give $`e_{i-1}=-A_i e_i`$ for $`e_i=q_i\alpha-p_i`$, and $`|q_i e_i|=1/(A_i+\beta_i)`$. The chosen parity ensures $`\mathrm{sign} e_i=\epsilon`$. Choose $`r_i=q_i/(2t)`$. The two convergent vectors in $`L_\alpha(r_i)`$ are unimodular as a lattice basis, and converge exactly to the displayed basis. The rotation freedom proved above restores the original coordinates. This answers the existence question without claiming one fixed badly approximable angle realizes all shapes (impossible, since its diagonal orbit is uniformly separated from the cusp).

## Prior work and what is new

- **Tevet** ([arXiv:2506.22863v2](https://arxiv.org/abs/2506.22863), published as above): Theorem 1 (nonempty Chabauty limits of every Fermat spiral are translates of closed subgroups of $`\mathbb R^2`$) and Theorem 2 (for BA $`\alpha`$, the limits are exactly the translates of an explicit family of lattices built from limits of $`(q_{j+1}/q_j,\,q_j(q_j\alpha-p_j),\,q_{j+1}(q_{j+1}\alpha-p_{j+1}))`$, with covolume $`\pi`$ by his Proposition 12). For BA angles the classification above is a reformulation of Theorem 2, not a new result.
- **Akiyama**, *Spiral Delone sets and three distance theorem*, Nonlinearity 33 (2020) 2533–2540 (arXiv:1904.10815): the Fermat spiral is Delone iff $`\alpha`$ is BA; used for the absence of the empty limit in the BA case.
- **McMullen**, *Winning sets, quasiconformal maps and Diophantine approximation*, GAFA 20 (2010) 726–740: Theorem 1.3 (BA is absolute winning) and the properties listed after (1.5) in §1 (countable intersections, quasisymmetric invariance); used to find one rotation at which both ratios are BA.
- The convergent identities $`e_{i-1}=-A_ie_i`$, $`|q_ie_i|=1/(A_i+\beta_i)`$ and the reversal formula for $`q_{i-1}/q_i`$ are standard continued-fraction facts.
- **What is new here:** the classification for every irrational angle — in particular for non-BA $`\alpha`$: the empty set, all lines and some covolume-$`\pi`$ lattice occur, and every nonempty limit is a covolume-$`\pi`$ lattice or a line, so $`\mathbb Z\times\mathbb R`$ and lattices of other covolume never occur (answering Tevet's third question and correcting the conjectured list); and the realization of every covolume-$`\pi`$ lattice by some BA angle via the block continued-fraction construction (answering his second question). No later work addressing these questions was found (searches recorded in the review report).

## Reproducibility

`python3 checks/replay_fermat_spiral_limits.py` (mpmath; < 1 s) prints `50 centered linearization checks, 10 prescribed endpoint pairs, 4 cusp bounds passed`. The check is SANITY-ONLY: the proof does not use it. It tests the linearization estimate at the realization centres of one constructed $`\alpha`$ (45 of the 50 checks are asserted; the other five have $`n\le10000`$ and are skipped by the script's guard), the endpoint convergence to $`(\sqrt2-1,(1+\sqrt5)/2)`$, and four short-vector bounds for non-BA samples.
