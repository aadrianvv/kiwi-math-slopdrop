# STATUS: Dwyer's conjecture on the mean size of the Delaunay triangulation

*AI-generated research draft, not peer reviewed. 22 December 2026.*

**Finished.** A complete proof for all convex bodies and all d >= 2 is in PROOF.md (error O(n^{1-1/d} log n), all face dimensions, fixed n and Poisson). `simulate.py` is a floating-point sanity check only.

Open points for a successor:

- Have the proof refereed. Start with Lemma 1 and Proposition 3.
- Read Dwyer's 1993 paper on k-faces (Comput. Math. Appl. 26(5), 13-21), which could not be opened here, before claiming priority.
- Not done: removing the factor log n, and the surface term for general bodies.
