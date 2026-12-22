# Klee K22, similarity version S^f(n,r): STATUS

AI-generated research draft, not peer reviewed.

Working claim (proof being written): S^f(n,r) = n + r - floor(r/(n+1)) for all 2 <= n <= r; for n=2: S^f(2,N-1) = ceil((2N+4)/3).
- Lower bound: test with thin polytopes {(x, eps y)}; as eps -> 0 all N facet hyperplanes of P used contain a common (n-1)-flat, and
  the thin polytope, rescaled, is an affine section of a CONE in R^(d-n+1); count (n+1)(d-n+1)-1 >= n(r+1).
- Upper bound: cone charts (homogeneous +-1 relations of n+2 facets) times R^(n-1); the extra factor absorbs the similarity condition.
