# Territory t-klee: Klee's 1960 collection — survey and working notes

AI-generated research draft, not peer reviewed. Wording read in the retyped 2010 edition
(https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf).

## Result
`../kleek11w/PROOF.md`: last part of K11. Klee's inequality h(O,C) <= wC (which he says can be proved for n = 3 and calls
probable in general) is false for every n >= 3. The PROBLEM about the largest value of wC is solved only for n = 2 (3);
for n >= 3 the value lies in [n+1, 2n-1].

## Shortlist (one line per candidate)
- K11, max of wC for n >= 3: asymptotically 2n, see below.
- K11, f(R_n), rotund bodies: >= 2^(n-1)+1 by strictly antipodal sets; upper bound: no idea.
- K10, second problem (two equireciprocal points): trivially yes, foci of an ellipse. The cone problem after it is answered
  "no" by an oblique circular cone, which has two families of circular sections: with K the cone over the disc |x-c| <= r in the
  plane z = 1, c = ta, and H' = {z = 1 + a.x}, the projection of H' n K is a disc when t^2|a|^2 - 2t - r^2 = 0 (root t < 0).
  Too easy to count as a target; not searched in the literature.
- K9 (n >= 3), K4, K5 (n >= 4), K6 finite levels, K13 for 3 <= n <= 26: no idea; not worked on.
- K22: remaining value questions belong to the kleek22 rows; not worked on.

## Lead "is wC = n+1 always?": answered NO for large n (../kleek11w-high/PROOF.md, not refereed)
- Proved there: for large n some O-symmetric smooth C has wC >= 2n - 80n/ln n. With wC <= 2n-1 (kleek11w) the largest value is 2n - O(n/log n) in the
  first two classes. Method: symmetric hull of n^3 random points of the sphere; net over all k-tuples; greedy projection lemma.
- This corrects the conjecture n+1 suggested by the experiments quoted in kleek11w section 8 (they were in dimensions <= 8).
- Short arguments found, not written out or checked: any simplex, with O anywhere inside, is hit by its n+1 facet normals; w(K1 x K2) <= w(K1) + w(K2) - 1.
- Still open: exact value for n >= 3 (n = 3: 4 or 5), an explicit body with wC > n+1, the equireciprocal class.
- Failed: replacing the 2(n-1) vectors s e_i + d e_1 of the 2n-1 bound by n vectors h_i + d e_1 (sections near the farthest point can have many shapes); a thin body
  over two interlaced nets does not force 2n-2 vectors (vectors nearly parallel to the base hit everything); random pairs (y,m) with m independent of the
  covering vectors give no contradiction, one must let m depend on them.
- Most promising next step: referee kleek11w-high; then try 2n-1 exactly for large n, or n = 3.
- Other K-items: no lead was started. K22: values are being treated elsewhere (Zenodo 25583937, as reported by the coordinator; not read here).

## Verbatim wording of K11, last part (for the referee of kleek11w)
Copied from printed p. 30 (PDF p. 34) of the edition linked at the top; compared by eye with the page image. **That edition is a LaTeX
retyping made in 2010 (typed by M. Bun, edited by B. Grünbaum) of a faded mimeographed copy, not a scan of the original**, so a typing
error in the source cannot be excluded. The original mimeographed pages were not seen.

Definition of h:
> "Now for an interior point p of a convex body C, let us denote by h(p, C) the smallest integer k for which there exist k convex bodies
> D_1, …, D_k whose intersection is C, and such that for each D_i and each line L through p, the segment D_i ∩ L is longer than the segment
> C ∩ L. (The value of h(p, C) may vary with p; for example, if C is a parallelogram, then h(p, C) = 4 when p is the center of C but
> otherwise h(p, C) = 3.) Recall that for a convex body C which has O as an interior point, the polar body C^O is the set of all x such that
> sup_{y∈C}⟨x, y⟩ ≤ 1; C^O is again a convex body having O as an interior point, and (C^O)^O = C. From well-known properties of the operation
> ^O, in conjunction with the result of the preceding paragraph, the following may be deduced: if C is a convex body having O as an interior
> point, then f{C} = h(O, C^O) and h(O, C) = f{C^O}. Now for a class K of convex bodies, let K′ be the class of all members of K which have O
> as an interior point, and let hK be the largest of the integers h(O, C) for C in K′. Then we have fC_n = hC′_n, fJ_n = hJ_n, fR_n = hS′_n,
> n + 1 = fS_n = hR′_n, and fW_n = hZ_n."

Definition of f (p. 29): "Two points of a convex body will be called antipodal provided they lie in parallel supporting hyperplanes of the
body. For various classes K of convex bodies, determine the smallest integer k(= f K) such that every member of K admits a covering by k
closed sets, none of which includes two antipodal points." R_n = rotund ("its boundary contains no line segment"), S_n = smooth members.

Definition of w, the inequality, the problem:
> "Finally, let us consider one more problem which is related to those above. Suppose C is a smooth convex body in E^n which has O as an
> interior point, and let B denote the boundary of C. For each y in B, let n_y denote the unit outward normal to B at p. For each nonzero
> x ∈ E^n, let H_x denote the set of all y in B for which ⟨x, y⟩ > 0 and N_x the set of all y in B for which ⟨x, n_y⟩ > 0. Clearly B can be
> covered by n + 1 sets of the form H_x, and by n + 1 of the form N_x. Now let wC denote the smallest integer k such that B can be covered by
> k sets of the form H_x ∩ N_x. With the aid of a theorem of McMinn [10], it can be proved that h(O, C) ≤ wC when n = 3 (and it seems
> probable that this holds also for higher dimensions), so the relationship of the function w to the previous problems is evident. In
> particular, we note the following
> PROBLEM: For each n, determine the largest possible value of wC for n-dimensional smooth convex bodies having O as an interior point.
> Perform the same task for n-dimensional smooth convex bodies which are symmetric about O, and for those which have O as an equireciprocal
> point."

"at p" is so in the edition (y must be meant). [10] is McMinn, "On the line segments of a convex surface in E³", Pacific J. Math. 10 (1960).
Independent cross-check for the referee, using only Klee's own identities: hS′_3 = fR_3 >= gR_3, and gR_3 >= 5 because a rotund body can be put
around the bipyramid over a triangle with its 5 vertices pairwise antipodal (Grünbaum 1963: at most 5). So h(O,C) = 5 or more does occur
for smooth C in E³; the disagreement with the inequality is only about wC, which is at most 4 for that body (four explicit vectors).
