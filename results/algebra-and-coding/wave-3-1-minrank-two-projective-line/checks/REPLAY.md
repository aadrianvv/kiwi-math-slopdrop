# Replay — Wave 3.1

Role: **SANITY-ONLY** (added in the 2026-12 verification campaign). The proof is purely
combinatorial/linear-algebraic and uses no computation. Python 3.13, standard library only.
Run from this entry's directory.

`sanity_minrank_two.py`:

- (a) For q = 2 (all digraphs on n <= 4 labelled vertices) and q = 3, 4, 5 (n <= 3),
  enumerates every matrix fitting D with unit diagonal and decides `minrk_q(D) <= 2` by
  vanishing of all 3x3 minors (and `<= 1` by 2x2 minors), and compares with exhaustive
  search for a fair (q+1)-colouring of the directed complement. GF(4) is implemented by
  explicit tables. For q >= 3 and n <= 3 the palette is never binding, so these rows
  mainly test the self-loop criterion and the rank-one criterion.
- (b) For every labelled graph X with at least one edge on at most 5 vertices, checks
  that X is k-colourable iff the gadget digraph (arcs r_ab -> b, s_ab -> a, s_ab -> r_ab)
  is fairly k-colourable, k = 3, 4 (backtracking search).

```
python3 -I checks/sanity_minrank_two.py
```

Expected output (about 10 s CPU):

```
(a) q=2: characterisation and rank-one criterion hold for all 4165 digraphs on <= 4 vertices
(a) q=3: characterisation and rank-one criterion hold for all 69 digraphs on <= 3 vertices
(a) q=4: characterisation and rank-one criterion hold for all 69 digraphs on <= 3 vertices
(a) q=5: characterisation and rank-one criterion hold for all 69 digraphs on <= 3 vertices
(b) gadget equivalence holds for all 1094 labelled graphs with >= 1 edge on <= 5 vertices, k = 3, 4
```
