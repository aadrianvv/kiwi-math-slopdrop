> **ID:** `Wave 36.2` · **Category:** Self-Posed Follow-Up
> **Field:** Graphs, algorithms and games · **Source Year:** —
> **Target / Source:** Self-posed
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/grid_four_turns.py`](checks/grid_four_turns.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A change of D-finiteness at four identical compressed turns (self-posed)

The triple-turn question [MO495239](https://mathoverflow.net/questions/495239/is-the-generating-function-for-triple-turn-avoiding-grid-hamiltonian-paths-d-fin) is answered in its thread (rectangle-snakes). This is a separate follow-up, not a solution to a previously posed open problem. For every fixed r≥4, the bivariate ordinary generating function of directed Hamilton paths from upper left to lower right of rectangular grids, forbidding r successive identical nonstraight turns, is not D-finite.

**Construction.** Use E,S,W,N with row coordinate increasing down. Each following string denotes all steps of one small path:
- A: `EEESSESSWNWNNWWSESWSSENESEEENNNNWNE`, in a 6-by-6 grid, upper left to upper right.
- B: `EEESSESWWNNWWSESWSSENESENESENNNNWNE`, same interfaces.
- T: `EESENESSWSESWWNNWNWSSESWSEEEE`, width 5 and height 6, upper left to lower right.

Each visits every cell once, begins and ends with E, and has no four identical compressed turns. Each compressed turn string starts with exactly one R. A and B have final run RR; T ends in LL. These finite assertions can be checked directly from the strings.

Make a strip of height 6 from j independent A/B choices followed by T from left to right, joining consecutive paths by one E step. At each join the two incident runs of R have total length 3. Use an odd number t of strips, horizontally reflecting every even strip (substituting W↔E and swapping R↔L). Neighboring end and start points lie in the same column, one unit apart vertically. At their join E,S,W introduces RR, surrounded by L on both sides, or its reflected equivalent. The final path goes from upper left to lower right. Thus at size k=6t and n=6j+5 there are at least 2^(tj) paths. The bound holds also for r>4.

**Strip rationality.** For fixed height and fixed r, a column word over a finite alphabet records orientations and presence of all vertical edges and horizontal edges across the next cut. Monadic second-order logic on columns defines the desired words: degrees and endpoints are local, the selected edges are connected if every nontrivial vertex bipartition is crossed, and a compressed forbidden turn run is expressible by r turns of the same sign joined by positive straight runs. For fixed height, a vertex set is encoded as one subset of columns per row; directed straight reachability is definable as membership in every successor-closed set containing the start. Thus the finite-word automaton theorem makes the strip GF rational. Equivalently, one can transfer finite path-component endpoint direction and capped turn-run data. This uses exactly the orientation in the original definition, not an unrestricted path model.

**Non-D-finiteness.** Let F_k(x) be the rational GF at height k. If the bivariate series were D-finite, there would be a nonzero polynomial-coefficient differential operator in x annihilating it. Remove the common least power of y from the coefficients. Then at each y degree k, the same nonzero specialized operator L_0 in x acts on F_k, with inhomogeneous terms built from lower-height rational functions. At any finite point away from the zero set of the leading coefficient of L_0, induction shows no F_k has a pole: if it had a pole of order p, the top derivative has order p+ord(L_0), strictly larger than all lower derivatives, while the right side is regular. An order-zero L_0 gives the same conclusion directly.

Each F_{6t} for odd t has finite positive convergence radius at most 2^(-t/6) by the construction. Positivity of the radius follows from the elementary upper bound 4^(kn) on length-kn grid direction strings. Positivity or rationality ensures some pole of that modulus. The radii tend to zero; hence the union of finite nonzero poles cannot be finite. Contradiction.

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

Use `python checks/grid_four_turns.py` to verify the three tiles and
114 assembled paths; correctness for arbitrary tilings is in the join
argument, not the finite examples.
