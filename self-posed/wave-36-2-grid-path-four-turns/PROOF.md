> **ID:** `Wave 36.2` · **Category:** Self-Posed Follow-Up
> **Field:** Graphs, algorithms and games · **Source Year:** —
> **Target / Source:** Self-posed
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/grid_four_turns.py`](checks/grid_four_turns.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-36-2.md)

---

# A change of D-finiteness at four identical compressed turns (self-posed)

The triple-turn question [MO495239](https://mathoverflow.net/questions/495239/is-the-generating-function-for-triple-turn-avoiding-grid-hamiltonian-paths-d-fin) is answered in its thread (rectangle-snakes). This is a separate follow-up, not a solution to a previously posed open problem. For every fixed r≥4, the bivariate ordinary generating function of directed Hamilton paths from upper left to lower right of rectangular grids, forbidding r successive identical nonstraight turns, is not D-finite.

**Statement.** For $`k,n\ge1`$ let $`c_r(k,n)`$ be the number of Hamilton paths of the $`k\times n`$ grid graph (height $`k`$, width $`n`$) that start at the upper-left corner, end at the lower-right corner, and whose compressed turn word (one letter $`L`$ or $`R`$ per $`\pm90^\circ`$ turn, straight steps omitted, exactly as in [MO495239](https://mathoverflow.net/questions/495239)) contains neither $`L^r`$ nor $`R^r`$. Let $`C_r(x,y)=\sum_{k,n\ge1}c_r(k,n)x^ny^k`$.

*Theorem.* For every fixed $`r\ge4`$, each row series $`F_k(x)=\sum_n c_r(k,n)x^n`$ is rational, but $`C_r(x,y)`$ is not D-finite (not even D-finite in $`x`$ over $`\mathbb Q(y)`$).

MO495239 asks whether $`C_3`$ is D-finite; in that thread $`c_3(k,n)\le2`$ (comment of P. Taylor, proved in the answer), so $`C_3`$ is rational. The case $`r\ge4`$ is a self-posed variant, not a question asked in the source.

**Construction.** Use E,S,W,N with row coordinate increasing down. Each following string denotes all steps of one small path:
- A: `EEESSESSWNWNNWWSESWSSENESEEENNNNWNE`, in a 6-by-6 grid, upper left to upper right.
- B: `EEESSESWWNNWWSESWSSENESENESENNNNWNE`, same interfaces.
- T: `EESENESSWSESWWNNWNWSSESWSEEEE`, width 5 and height 6, upper left to lower right.

Each visits every cell once, begins and ends with E, and has no four identical compressed turns. Each compressed turn string starts with exactly one R. A and B have final run RR; T ends in LL. These finite assertions can be checked directly from the strings.

Make a strip of height 6 from j independent A/B choices followed by T from left to right, joining consecutive paths by one E step. At each join the two incident runs of R have total length 3. Use an odd number t of strips, horizontally reflecting every even strip (substituting W↔E and swapping R↔L). Neighboring end and start points lie in the same column, one unit apart vertically. At their join E,S,W introduces RR, surrounded by L on both sides, or its reflected equivalent. The final path goes from upper left to lower right. Thus at size k=6t and n=6j+5 there are at least 2^(tj) paths. The bound holds also for r>4.

**Strip rationality.** For fixed height and fixed r, a column word over a finite alphabet records orientations and presence of all vertical edges and horizontal edges across the next cut. Monadic second-order logic on columns defines the desired words: degrees and endpoints are local, the selected edges are connected if every nontrivial vertex bipartition is crossed, and a compressed forbidden turn run is expressible by r turns of the same sign joined by positive straight runs. For fixed height, a vertex set is encoded as one subset of columns per row; directed straight reachability is definable as membership in every successor-closed set containing the start. Thus the finite-word automaton theorem makes the strip GF rational. Equivalently, one can transfer finite path-component endpoint direction and capped turn-run data. This uses exactly the orientation in the original definition, not an unrestricted path model.

**Non-D-finiteness.** Let F_k(x) be the rational GF at height k. If the bivariate series were D-finite, there would be a nonzero polynomial-coefficient differential operator in x annihilating it. Remove the common least power of y from the coefficients. Then at each y degree k, the same nonzero specialized operator L_0 in x acts on F_k, with inhomogeneous terms built from lower-height rational functions. At any finite point away from the zero set of the leading coefficient of L_0, induction shows no F_k has a pole: if it had a pole of order p, the top derivative has order p+ord(L_0), strictly larger than all lower derivatives, while the right side is regular. An order-zero L_0 gives the same conclusion directly.

Each F_{6t} for odd t has finite positive convergence radius at most 2^(-t/6) by the construction. Positivity of the radius follows from the elementary upper bound 4^(kn) on length-kn grid direction strings. Positivity or rationality ensures some pole of that modulus. The radii tend to zero; hence the union of finite nonzero poles cannot be finite. Contradiction.

## Prior work and what is new

**Scope and prior art.** The Büchi–Elgot–Trakhtenbrot theorem gives
the regular-language step. The pole technique is a standard anisotropic
non-D-finiteness obstruction; compare [Bousquet-Mélou–Petkovšek](https://arxiv.org/abs/math/0211432)
and Rechnitzer's anisotropic self-avoiding polygon results. These are not
the exact same statistic or path class. The new ingredient here is the
explicit four-turn grammar-compatible gadget family that yields
uniform area-exponential growth. Targeted searches for four allowable
compressed turns, the exact source ID, public proofs, and prior local
waves found no matching theorem. The result is scored only as a self-posed
follow-up. The original triple-turn answer predates it.

The obstruction used here (an operator in $`\partial_x`$ annihilating $`\sum_k F_k(x)y^k`$
confines the poles of all rational $`F_k`$ to a finite set) is the $`x`$-direction analogue
of the singularity test of M. Bousquet-Mélou and A. Rechnitzer, *Lattice animals and heaps
of dimers*, Discrete Math. 258 (2002) 235–274 (stated as Theorem 15 in A. Rechnitzer,
*Haruspicy 2: The anisotropic generating function of self-avoiding polygons is not
D-finite*, J. Combin. Theory Ser. A 113 (2006) 520–546, [arXiv:math/0406450](https://arxiv.org/abs/math/0406450):
for D-finiteness in $`y`$ the poles of the coefficients have finitely many accumulation
points). Rationality of fixed-height strip series is the standard transfer-matrix (finite
automaton) fact, here via Büchi–Elgot–Trakhtenbrot. What this writeup adds: the explicit
tiles A, B, T showing $`c_r(6t,6j+5)\ge2^{tj}`$ for $`r\ge4`$, which with the two standard
facts gives non-D-finiteness, in contrast with $`r=3`$.

## Reproducibility

Computation role: SANITY-ONLY (the three tiles are finite strings that can be checked by
hand; the general tiling is covered by the join argument above).

```
python3 checks/grid_four_turns.py
```

Standard library only; runtime under 0.1 s. Expected output: the compressed turn words of
the three tiles and `114 assembled paths checked`. The script checks that each tile is a
Hamilton path of its block with the stated endpoints, end steps and turn-word ends, with no
run of 4 equal turns, and assembles all $`2^{tj}`$ paths for
$`(j,t)\in\{(1,1),(3,1),(1,3),(2,3),(1,5)\}`$; correctness for arbitrary tilings is in the
join argument, not the finite examples.
