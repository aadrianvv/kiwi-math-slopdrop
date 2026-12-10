# Replay — Wave 3.7 (convex polytopes with arbitrary period sequences)

Role: **SANITY-ONLY.** The theorem is proved by hand in `../PROOF.md`; no step depends on
these scripts. They were written independently of the proof text in the December 2026
verification campaign and count lattice points exactly (integer arithmetic and `Fraction`s;
no floating point in any assertion).

Dependencies: Python 3 (tested 3.13.18), numpy (tested 2.5.3), sympy (tested 1.14.0).
Run from this entry's directory; `-B` avoids writing `__pycache__` into the repository.

| Command | What it checks | Runtime |
|---|---|---|
| `python3 -B checks/test_caps.py` | §2: for the caps $`Q_\pm=U\,T_\pm`$ ($`D=2,3,4`$; $`p\in\{2,3,4,6\}`$; small $`U`$), the Ehrhart quasi-polynomial (exact Lagrange fit per residue, verified on an extra point) has periodic part only in degree 0, and its averaged $`p`$-pivot equals the Bernoulli prediction of §§1–2. | 1 s |
| `python3 -B checks/test_caps.py --signs` | additionally prints, from the (verified) Bernoulli prediction, the largest $`U<150`$ at which the two pivots fail to have opposite signs, for $`2\le D\le8`$, $`p\in\{2,3,4,5,6,12\}`$. | 4 s |
| `python3 -B checks/test_wedge_cut.py` | §3: the wedge over a cap ($`i=1,2`$) has no nonconstant coefficient above degree $`i`$, and its degree-$`i`$ periodic part is $`\prod_jC_j`$ times the degree-0 periodic part of the cap (6 cases). §5: the removed count $`\binom{\lceil Mk/p\rceil+d-1}{d}`$ against brute force, its degree-$`(d-1)`$ periodic part $`(M/p)^{d-1}g(\{Mk/p\})/(d-1)!`$, and $`\beta_p(g)=-\tfrac12\prod_{s\mid p\ \mathrm{prime}}(1-1/s)`$ ($`d\le4`$). | 1 s |
| `python3 -B checks/test_planar_end_to_end.py` | the whole construction in the plane ($`d=2`$): grafts (Appendix lemma, with locality asserted at every step), cap packages, cuts and the triangular solve, for targets $`(p_0,p_1)\in\{(2,1),(1,2),(3,2),(4,2),(2,4),(6,1)\}`$; then the period sequence of the final convex polygon is computed by brute-force lattice-point counting and compared with the target and with the sum of local contributions. Optional targets as arguments, e.g. `python3 -B checks/test_planar_end_to_end.py 2,3`. | 40 s |

Cut package in the planar test: it uses the nodes $`M=r`$ and $`M=2p-r`$ ($`r=1,\dots,p-1`$)
instead of the full moment-matched package of §5. This keeps the degree-0 effect invariant
(all the triangular solve needs); the least period of the degree-1 coefficient is then
checked by brute force rather than by the pivot argument.

## Expected output

stdout sha256 (deterministic scripts):

- `test_caps.py`: `5de0784fec28d0c576e9d5a735b3831efee0169bee51058ffa586315cc51fb06` (last line `ALL PIVOT FORMULAS MATCH`)
- `test_caps.py --signs`: `c171b71ec10628a8e1900a60d4a4e8dec9941d417ed3174060d72ce0e459aecd`
- `test_wedge_cut.py`: `30184ee54ec533e6e1d0aa9a0616317e758d79dc9566461d6083022b9dd4eab3`

`test_planar_end_to_end.py` prints timings, so compare lines instead (timings omitted):

```
target (p0,p1,p2)=(2,1,1): cuts=0x3, cap packages {(2, -1): '4/3'} x3; local operations: 4
   final convex polygon: 48 vertices, coordinates up to 8640; brute-force period sequence (2, 1, 1) (target (2, 1, 1)): OK; agrees with sum of local contributions: True
target (p0,p1,p2)=(1,2,1): cuts=2x1, cap packages {(2, 1): '3'} x1; local operations: 5
   final convex polygon: 43 vertices, coordinates up to 8640; brute-force period sequence (1, 2, 1) (target (1, 2, 1)): OK; agrees with sum of local contributions: True
target (p0,p1,p2)=(3,2,1): cuts=2x2, cap packages {(3, -1): '1/2', (2, 1): '3'} x2; local operations: 12
   final convex polygon: 61 vertices, coordinates up to 25920; brute-force period sequence (3, 2, 1) (target (3, 2, 1)): OK; agrees with sum of local contributions: True
target (p0,p1,p2)=(4,2,1): cuts=2x3, cap packages {(4, -1): '1/3', (2, 1): '4'} x3; local operations: 21
   final convex polygon: 85 vertices, coordinates up to 17280; brute-force period sequence (4, 2, 1) (target (4, 2, 1)): OK; agrees with sum of local contributions: True
target (p0,p1,p2)=(2,4,1): cuts=6x12, cap packages {(4, 1): '3/4', (2, -1): '5/12'} x12; local operations: 104
   final convex polygon: 301 vertices, coordinates up to 155520; brute-force period sequence (2, 4, 1) (target (2, 4, 1)): OK; agrees with sum of local contributions: True
target (p0,p1,p2)=(6,1,1): cuts=0x6, cap packages {(6, -1): '1/6', (3, 1): '1/3', (2, 1): '1/2'} x6; local operations: 12
   final convex polygon: 71 vertices, coordinates up to 25920; brute-force period sequence (6, 1, 1) (target (6, 1, 1)): OK; agrees with sum of local contributions: True
ALL PLANAR TARGETS REALIZED
```

The optional target `2,3` was also run once (76 local operations, 296-vertex polygon,
period sequence (2, 3, 1) confirmed, about 12 minutes). Target `1,6` (799 operations) was
stopped unfinished after about 20 minutes and is not claimed.

Script sha256: `qp.py` `33ed5581…aaa5c`, `poly2d.py` `14f890c5…b373`, `test_caps.py`
`863419f4…3693`, `test_wedge_cut.py` `e309e923…fdd3fd`, `test_planar_end_to_end.py`
`e2715e6f…87b5`.

Coverage: dimension 2 end to end; components in dimensions up to 4 (caps, cuts) and wedges up
to $`d=4`$. Nothing here tests the general-dimension argument beyond these instances.
