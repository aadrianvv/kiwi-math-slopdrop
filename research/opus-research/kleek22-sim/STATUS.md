# Klee K22, similarity version S^f(n,r): STATUS

AI-generated research draft, not peer reviewed.

Two claims, proofs found, being written up in PROOF.md:
1. S^f(n,r) = n + r - floor(r/(n+1)) for all 2 <= n <= r; for n=2, S^f(2,N-1) = ceil((2N+4)/3) (one MORE than the naive count (2N+2)/3 when N = 0,2 mod 3).
   - Lower bound: thin polytopes {(x, eps y)}; as eps -> 0 all N facet hyperplanes of P used contain a common (n-1)-flat, and
     the thin polytope, unsquashed, is an affine section of a CONE in R^(d-n+1); count (n+1)(d-n+1)-1 >= n(r+1).
   - Upper bound: cone charts (homogeneous 0,+-1 relations of n+2 facets) times R^(n-1); the extra factor absorbs conformality. n=2: one explicit polytope.
2. Convex bodies: xi^{s,f}(2,r) = ceil(2(r+2)/3): countably many charts, transversality with generic v_i, infinite gluing on a sphere.
