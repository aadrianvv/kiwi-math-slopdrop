# Status: Klee K22, affine case, n >= 3 (slug kleek22-high)

*AI-generated research draft, not peer reviewed.* Source and full proof: [PROOF.md](PROOF.md).

**Verdict: PARTIAL** (written, tested on samples, not yet refereed independently).

* Proved: A^f(n,r) = xi^{a,f}(n,r) = ceil(n(r+1)/(n+1)) for all r if n <= 6, and for every n unless r+1 = k(n+1) with 2 <= k < (n-2)/2.
* In those exceptional cases (first one: n = 7, r = 15) the value is kn or kn+1.
* Open: Claim G in PROOF.md section 8, which would remove the exceptions. No counterexample in random tests (n = 2, 3, 4).
* Not solved: the similarity version S^f(2,r); only Klee's bounds and the parameter count are recorded.
* Literature: no earlier determination found; Lindenstrauss 1966, Davis 1953, Shephard 1964 and Melzak 1959 not read, so priority is provisional.

Dead ends: (1) attaching the last block by a generic relation gives infinite weights when the standard parts of W do not contain two disjoint
bases. (2) If e lies in the cone of B minus the pivot, no choice of h for the same partition gives a full-dimensional recession cone.
(3) Moving the polar base point does not help: "a positive combination of at most n slacks is constant" does not depend on it.
(4) Comparing coordinates as in section 6 fails for supports smaller than n, because the new point may enter with coefficient 0.

Files: PROOF.md, check_charts.py, check_gluing.py.
