# Hall's acute-triangle conjecture: status

AI-generated research draft, not peer reviewed. Verdict so far: NOT SOLVED (work in progress).

Source: G. R. Hall, J. Appl. Probab. 19 (1982) 712-715; Khan, arXiv:1704.05913, sec. 1.1. Literature search 2026-12-22: open.

Reduction found: P(acute)=(3Q-1)/2, Q=P(z in the slab orthogonal to xy between x and y).
Replace the orthogonal slab for each direction e of xy by the best slab (normal xi with xi.e=1 chosen
to maximise). This gives an SL(n)-invariant V(K) >= Q(K), equality for balls. Hall follows from V(K)<=V(ball).
Numerically V increases under Steiner symmetrisation. Trying to prove this by shadow systems.

2026-12-22 update. Pointwise-in-direction concavity of the Steiner step for V is FALSE (random polygons), so the shadow
system proof fails direction by direction. New route ("two-body certificate"): slice K by chords parallel to xy; Q = average over
directions of  iint T(chord,chord') ds ds'. Seek omega(v) on R^2 with T <= int int_{chord x chord'} omega for every pair of
parallel chords, equality for pairs of chords of the unit disk, circular mean of omega nonincreasing; then Riesz gives Hall in the plane.
omega is uniquely determined inside |v|<=2 by tangency; checking the two conditions.

Update: the translation-invariant two-body certificate is infeasible (circular mean increases); adding one-body terms, a local LP also
infeasible (code lp.py, floating point). Next route: with |K|=|B|=pi, common centroid, D=1_K-1_B, expand the trilinear functional
Q(K)=Q(B)+3Q(D,B,B)+3Q(D,D,B)+Q(D,D,D). Numerically the cubic term is only 0-15% of the (negative) linear+quadratic part
for square, hexagon, triangle, rectangles and ellipses up to 2:1 (cub.py). Looking for a rigorous bound.

Further observations (numerical only):
* Flow criterion: P increases under curve shortening iff mean of alpha(p)=P(acute | one vertex p) over boundary w.r.t. curvature
  measure is <= P(K). True with large slack in all tests (flow.py). Under K+tB: arclength mean of alpha >= P(K); equality for
  polygons circumscribed about a circle. Either inequality for all convex K would prove the planar conjecture.
* Radial split: f = rotation average of 1_K about the centroid, D=1_K-f. Then Q(K)=Q(f)+3Q(D,D,f)+Q(D,D,D), no linear term.
  Numerically (rad.py), for all shapes tried (square, hexagon, triangle, ellipses, rectangles to 6:1, half disk, thin triangle):
  Q(f)<=Q(B), Q(D,D,f)<0, and |Q(D,D,D)| <= about 8% of |3Q(D,D,f)|. If sigma is a reflection through the centroid and
  f=(1_K+1_{sigma K})/2, D=(1_K-1_{sigma K})/2, then Q(K)=Q(f)+3Q(D,D,f) EXACTLY (odd terms vanish).
  So the conjecture reduces to a sign statement for a quadratic form, plus the radial case. Testing these.
