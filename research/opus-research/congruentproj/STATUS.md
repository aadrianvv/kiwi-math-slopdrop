# congruentproj: status (AI-generated research draft, not peer reviewed)

Source: Gardner, Geometric Tomography, Problem 3.2, direct variant ("Suppose K1, K2 convex bodies in E^3 with K1|S
directly congruent to K2|S for all S in G(3,2). Is K1 a translate of +-K2?"), listed as open in Gardner's update
https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf (Section on Problem 3.2).

Literature check: no published solution found (arXiv, web, December 2026).

Current route (candidate full proof, being written and attacked):
1. U = open set of normals where neither angle 0 nor pi works. On U the common even part is constant (mode argument with
   D_+F_m = D_-F_{m-2}); hence support functions are C^{1,1} on the union of circles u^perp, u in U.
2. On U, commutator gives three-term recursion for m F_m e^{im alpha/2}, so mF_m is geometric in m. Either pure cubic or
   no symmetry, so the angle is single valued.
3. Boundary points of U are directions where both projections are discs; great circle covering + antipodal argument: U empty.
4. Angles all 0/pi: covering argument. Higher n for planar projections: elementary linear algebra.
