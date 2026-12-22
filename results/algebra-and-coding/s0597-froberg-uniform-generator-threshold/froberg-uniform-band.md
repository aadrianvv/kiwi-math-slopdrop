# Full-series corollary of the short initial window

Let n=m+1≥3, f(v)=binom(v+m,m) for v≥0 and 0 otherwise, and L=L_m=(m+1)^m[(3m+1)binom(2m−1,m)+4]. Work in characteristic zero. For a finite list of positive degrees d_i with D=min d_i, suppose that at least

    (4L+2)^m

of the degrees are ≤(1+1/(4L))D. The others may be arbitrary. Then general forms in those degrees have the full Hilbert series predicted by Fröberg, i.e. the positive truncation of ∏(1−z^{d_i})/(1−z)^{m+1}. This also gives a d-independent threshold in the equal-degree case, much coarser than the n=5 threshold of froberg-uniform-r.md.

Indeed take t*=D+⌊D/(2L)⌋. In every degree t from D to t*, omit all d_i>t since their contribution to the degree-t map is zero. The maximum active multiplier degree t−D is ≤t/L. Thus by froberg-uniform-rank.md the quotient dimension is max(0,f(t)−Σ_i f(t−d_i)) in all those degrees simultaneously (intersect finitely many nonempty opens on the space of all coefficients). Below D the quotient is the whole polynomial piece. Since t*<2D the signed series through t* has exactly these untruncated differences as coefficients, with no pair terms.

Put q=⌊D/(4L)⌋. Each of the indicated forms has degree at most D+q and contributes at least f(q) inputs at t*, since ⌊D/(2L)⌋≥2q. From D≤4L(q+1)−1 one has

    t*+1 ≤ (4L+2)(q+1),       f(t*)/f(q) ≤ [(t*+1)/(q+1)]^m.

Hence the signed coefficient is nonpositive by t*. Take its first nonpositive index T. The quotient has exactly the signed dimensions before T and is zero at T. Multiplying by linear forms shows it stays zero in every higher degree, regardless of any remaining generators with d_i>T. This proves the corollary.
