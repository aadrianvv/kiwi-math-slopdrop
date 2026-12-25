# Territory t-klee: Klee's 1960 collection — survey and working notes

AI-generated research draft, not peer reviewed. Wording read in the scan/retyped edition
(https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf).

## Shortlist
- K11, last problem (covering number wC of a smooth body by sets H_x ∩ N_x): IDEA ALIVE (see below).
- K11, f of rotund bodies: lower bound 2^(n-1)+1 from strictly antipodal sets; upper bound no idea.
- K10, two equireciprocal points: trivially yes (foci of an ellipse); the cone problem that follows it is
  answered by the two families of circular sections of an oblique circular cone. Not a real target.
- K6 for finite levels, K13 for 3 <= n <= 26, K9 (n >= 3), K4: no idea tested yet.

## Findings so far (K11, w)
1. wC <= 2n-1 for every smooth C with O interior: X = {-e1} u {±e_i + d e1 : i>=2}, e1 = farthest boundary point.
2. Some smooth (even centrally symmetric) C has wC >= 2n-2 (thin body over an opaque pair of finite sets in S^(n-2)).
3. Klee's inequality h(O,C) <= wC, which he says can be proved for n = 3 and is probable in general, is false for n >= 3
   (triangular prism: w = 4, h >= 5 after smoothing).
