# Klee K22, similarity version S^f(n,r): STATUS

AI-generated research draft, not peer reviewed.

**SOLVED, pending independent review: see PROOF.md.**
1. S^f(n,r) = n + r - floor(r/(n+1)) for all 2 <= n <= r. For n=2: S^f(2,N-1) = ceil((2N+4)/3), with one explicit polytope. Simplices: 2n (the 2n-cube works).
2. Convex bodies in the plane case: xi^{s,f}(2,r) = ceil(2(r+2)/3).

The plain dimension count (2N+2)/3 is the truth for convex bodies but not for polytopes (off by one unless N = 1 mod 3).

Open: xi^{s,f}(n,r) for n >= 3 (bounds in Section 6), S^v(n,r) for n >= 3, r > n.
Not read: Naumann 1956 (possible overlap with Proposition 4), Lindenstrauss 1966. Zenodo search was blocked.

Files: PROOF.md, check_similar.py (needs mpmath; `python3 check_similar.py 600 2`, about 20 s).
