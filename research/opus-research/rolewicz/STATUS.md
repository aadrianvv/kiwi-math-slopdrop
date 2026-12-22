# Four plane norms in one three-dimensional normed space (Rolewicz 1966)

AI-generated research draft, not peer reviewed. **Verdict so far: NOT SOLVED, work in progress.**

## Exact question
J. C. Álvarez Paiva, https://mathoverflow.net/questions/153824 (Jan 2014, 0 answers when checked):

> Is it possible to find four norms ‖·‖_k (1 ≤ k ≤ 4) on the plane such that a three-dimensional normed space
> containing four subspaces isometric to these normed planes does **not** exist?

Background quoted there: Bessaga (Bull. Acad. Polon. Sci. 6 (1958) 97–101): for n > 2 there are N = N(n) norms on the
plane not contained in one n-dimensional space; "Rolewicz mentions that it is not clear whether we can take N(n) = n+1."
Rolewicz, Israel J. Math. 4 (1966) 135–138, abstract: three plane symmetric figures such that no symmetric body has
three *coaxial* central sections affinely equivalent to them. A comment of W. B. Johnson: the property is stable (compactness).

## Search (Dec 2026)
No solution found: MathOverflow (via API), OpenAlex (Rolewicz's paper: 0 citations), Crossref, zbMATH Open, arXiv,
Zenodo ("Rolewicz"), hexagonmath.org ("Rolewicz": no works match), web. Full text of Rolewicz 1966 not read (paywall).

## Numerical evidence (floating point, exploration only)
* Sequential LP over all placements: every quadruple tried (squares, hexagons, octagons, 16-gons, ~100 random polygons)
  embeds; five random polygons also embed. So the expected answer is POSITIVE (four always fit).
* Stronger forms that also held in every case tried:
  (1) cuboctahedral position: the 4 planes are the hexagonal planes of a cuboctahedron, each unit disc has an inscribed
      affine regular hexagon glued to the corresponding hexagon (4 free parameters; tight when 2+ discs are parallelograms);
  (2) *1-complemented* position: 8x8 rank-3 block operator with identity diagonal blocks and contractive off-diagonal
      blocks T_ij : X_i -> X_j (self-dual statement).
* Failing shortcuts: max/min-area affine hexagon in each disc (decoupled choice) does not suffice in (1); putting three norms
  in Auerbach position on coordinate planes and fitting the fourth between hull and the intersection of cylinders fails for
  some Auerbach choices.
* Strict non-global local maxima exist for "maximise sum log det T_ii under contraction constraints", so a pure KKT proof fails.
* Promising normal form ("R,S family"): planes E1:(x,u,u) E2:(x,-u,u) E3:(u,y,u) E4:(-u,y,u); K1,K2 through (±1,±1),(±R,0) and
  K3,K4 through (±1,±1),(±S,0) (coordinates (x,u) resp. (y,u)); for every norm and every R>1 such placements exist (1-parameter).
  If K_i has supports (±a,1-a) at (±1,1) (symmetric chord condition) crossing functionals are (±a,±a',1-a-a').

## Route being pursued (looks right)
R=S=2 (affine regular hexagons ±e,±p,±q, e=p-q, in every disc), hexagon chosen so that the support line at e is parallel to m=(p+q)/2
("b=0"). With F_p=(a+,1-a+), F_q=(-a-,1-a-) in coordinates e=(2,0),p=(1,1),q=(-1,1), a± in [0,1/2]. CLAIM to be proved: if all eight
a± lie in [1/4,1/2] the four discs embed. b=0 holds at critical points of Phi = 2*area(0pq)+area(cap over pq) as the hexagon turns; take the
MAX of Phi to get large a±. Euclidean disc: a±=1/4 (borderline), so a sharper sufficient condition than a>=1/4 is needed.
* In ratios r±=2a±: circle r=1/2, parallelogram r=1 (or 0). Crossing functionals are OK when all eight r's lie within a factor 2 of
  each other (b=0, R=S=2). Not every K has a b=0 hexagon with r±>=1/2 (random polygon found with best min r = 0.36), and a parallelogram
  only offers r=1, so decoupled b=0 selection is not enough by itself; testing selection "maximise cap(pq)/area(0pq)" instead.
* CORRECTION: the "a± in [1/4,1/2] suffices" claim is false: the condition is two-sided. If K_1 is a parallelogram then the supports of two
  other discs K_j,K_k at v_1j,v_1k must agree on v_jk (one exact equation, when K_j,K_k are smooth). Any proof must therefore contain an
  intermediate-value/extremal step coupling the discs; purely decoupled choices with slack cannot work.
* Useful reduction (Helly in dimension 1): four glued discs are compatible iff every three of them are (one-parameter extensions).
* Next tested: K_1,K_2,K_3 on coordinate planes in Auerbach position (max inscribed parallelogram), K_4 glued along its max-area affine hexagon.
