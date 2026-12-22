# STATUS
*AI-generated research draft. It has not been peer reviewed.*

**Target.** Lassak's survey arXiv:2012.13652v3, Problem 5, the two questions on the maximum perimeter of reduced spherical polygons of thickness below pi/2.

**State: SOLVED (claimed), see PROOF.md.** Both answers are yes. One step (Lemmas 10 and 11) is computer-assisted: interval arithmetic, `verify_boxes.py I` and `verify_boxes.py P`, under a second each. Needs an independent review; PROOF.md section 12 lists the steps most likely to be wrong.

**Files.** `PROOF.md` proof; `verify_boxes.py` rigorous part; `check_geometry.py` and `search_max.py` floating-point evidence only.

**Routes that were not enough on their own.**
- Convexity of F and phi_j <= pi/3 alone: the excess E = sum phi_j - pi has first-order size near the triangle, so it must be bounded.
- The cap bound E <= Phi(1-cos(sum s/2)) alone fails for X = sum 3tan^2(phi_j/2) above about 2.13, i.e. near the regular triangle.
- The centroid bound needs the parity of the gaps between the three largest angles; the odd case has to be excluded by the closing condition.

**Not done.** Lassak's 2015 paper itself was not opened (its results are used as quoted in the survey and in arXiv:2204.06317). The interval step has not been replaced by a hand proof.
