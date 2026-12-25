# Territory t-nsw: open problems of Nagy–Schütt–Werner (arXiv:1809.10925) and neighbours

AI-generated working notes; not peer reviewed. Problem numbers are those of the arXiv source (15 problems).

## Survey (one line per problem)
- 1, 2: done (nsw-depth). 7: done (nsw7). 8: negative note in the repo. 10: partial note. 12: two concrete questions done in the repo.
- 3 (when does Funk's theorem extend to measures): vague; survey's own Theorem (halfspace = angular symmetry) nearly answers it.
- 4 (stability of the minimal depth for probability measures): IDEA. Helly gives d+1 halfspaces of mass <= Pi covering R^d; read
  the cover as approximate structure. The survey's list of minimisers looks wrong (three small discs also give 1/3). -> FIRST TARGET
- 5 (Dupin under weaker conditions): idea, easy: two-sided traces on the minimal hyperplane; modest.
- 6 (strict convexity): easy sufficient condition from Dupin; no characterisation in sight.
- 9 (C^1, C^2 boundaries): IDEA. Equality analysis in Steps 4-5 of nsw7 should give an iff for C^1 for symmetric s-concave
  measures: a corner at z forces the (marginal) density to be constant along [-z,z]. -> SECOND TARGET
- 11 (ellipsoid sandwich): vague. 13 (reconstruct halfspace masses): no idea, impossible in general since depth is not injective.
- 14 (homothety conjecture): no idea. 15 (simplicial volume depth): classical zonoid volume formula, not a real problem.

## Finding while surveying
- Nagy's habilitation thesis (mff.cuni.cz/cs/vedecka-rada/nagy-thesisshort.pdf, p. 11) poses as open "whether (strictly)
  symmetric s-concave distributions with smooth densities possess smooth floating bodies". The Problem 9 idea answers it:
  yes under strictness (no smoothness of the density needed), no without strictness (plateau example). Main proof idea:
  exact identity 2q(q+q'')rho = int Phi dm + beta int s^2 a^{-beta-1} D, limit of smooth approximants, equality case.
  Write-up goes to ../floatsmooth/PROOF.md.
- Problem 4: Gruenbaum's 1960 paper states the minimisers correctly (mass 1/(d+1) in each vertex region of a simplex); the survey
  misquotes it (uniform on vertices). Stability in total variation with LINEAR rate, dist_TV(P, minimisers) <= C_d (Pi(P)-1/(d+1)),
  follows from Helly: for c > Pi(P) there are d+1 open halfspaces of mass < c covering R^d; delete overlaps, rebalance the
  cells to mass 1/(d+1); any measure giving mass 1/(d+1) to each of d+1 covering halfspaces is a minimiser. Closeness to
  simplex vertices fails already for minimisers (three small discs). Near the other end (Pi close to 1/2): sharp W1 rate for the
  distance to angular symmetry on the sphere should be eps^{min(1,2/d)} (hemispherical transform + Matousek discrepancy). NOT WRITTEN UP.

## State after the first session
- DONE: ../floatsmooth/PROOF.md (thesis question + Problem 9 for symmetric s-concave measures). Awaiting a referee.
- NEXT (ready to write): Problem 4, plan above.
- Side information for nsw7 and nsw-depth: Bobkov's 2010 paper IS readable at
  https://www-users.cse.umn.edu/~bobko001/papers/2010_PTRF_Norms.pdf . Theorem 6.1 there is the case kappa >= -1 with the sentence
  "We do not know whether any restriction on kappa may be removed." Its tool (Lemma 6.2: 1/W convex for kappa >= -1) confirms the
  referee's guess about the barrier. Section 6 was read; the rest was only searched by keyword.

## Second session
- DONE: ../depthstab/PROOF.md (Problem 4: two-sided linear stability in total variation, all probability measures). Short proof.
- Literature check done with OpenAlex, Crossref, zbMATH, arXiv, web: closest is Groemer 2000 and arXiv:2410.12072 (convex bodies only).
- Open side questions: best constant between d and 2d (d=1: exactly 1; for d=2 a rotation heuristic suggests at most 3).
- Remaining live idea: near-symmetric end. If Pi(P) >= 1/2 - eps, W1 distance on the sphere from the radial projection of P at its median to the
  even measures should be of order eps^{min(1,2/d)}; upper bound by smoothing + the hemispherical transform multipliers n^{-d/2} on odd
  degrees, lower bound by half-space discrepancy (Matousek 1995). Not posed verbatim in the survey (its stability problem concerns the
  minimal end), so check a source and the literature (Groemer, Hug, Schneider on hemispherical transform stability) first.
