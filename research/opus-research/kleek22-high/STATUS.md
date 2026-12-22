# STATUS (in progress): Klee K22, sections of dimension n >= 3

*AI-generated research draft, not peer reviewed.*

Target: A^f(n,r) = ceil(n(r+1)/(n+1)) =: N - k, where N=r+1, k=floor(N/(n+1)).

Working reformulation (N polar points u_i in K^n, hat u=(1,u), e=(1,0)): a chart is a real configuration omega_1..omega_N in R^k and f in R^k;
it covers U if sum lambda_i omega_i (x) hat u_i = f (x) e has a positive FINITE solution. Key simplification over kleek22: the signs of omega_i are free,
so positivity costs nothing; only finiteness of |lambda_i| matters. Hence no "hexagon lemma" with 0 in a triangle is needed.

* k=1 trivial; (n+1) not dividing N: remove (n+1)-tuples outside a basis of positions (easy).
* N = k(n+1): exchange argument (maximise |det C| over partitions B|C with B a basis of positions; shortest cycle) gives a finite relation. 
* Remaining care: gluing needs a full-dimensional recession cone (or product type charts).

## Update 2
* Literature: no determination for n>=3 found (OpenAlex citing works, Crossref, zbMATH, arXiv, Zenodo, hexagonmath, web).
* Expected theorem: formula holds for all (n,r) except possibly N=k(n+1), n>=5, 2<=k<n/2, where the value is kn or kn+1.
  Gluing uses two chart types: (I) full recession cone; (II) product Delta^{m-1} x cone, m=2..n (needs n(n-1)/2+1 <= kn).
* Open "Claim G" that would remove the exception: there is always a robust M (n points, positions independent, relation of the other n+2 points
  heavy outside span M) with e not in cone(M). Random exact tests: no counterexample.
