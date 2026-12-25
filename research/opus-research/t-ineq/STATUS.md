# Territory t-ineq: sharp inequalities between classical functionals of convex sets (AI-generated draft, not peer reviewed)

Survey. Open planar Santaló diagrams as of González Merino (arXiv 2309.07772, 2023): (A,p,D), (p,D,r), (A,r,w), (p,r,w), (A,R,w), (p,R,w).

- (p,D,r) upper boundary: LIVE. Numerics (LP over support functions) give, for D=1: strip-slice for r<=0.2636,
  isosceles triangle with two sides D for 0.2636<=r<=sqrt3/6, Reuleaux triangle cut by three lines for
  sqrt3/6<=r<=1-1/sqrt3, constant width afterwards. Mechanism: g=1-w satisfies g''+g<=1, so g(t0)>=d forces a "window" of loss
  2(a-sin a), cos a=1-d, around t0. Writing the proof.

Proof plan for (p,D,r), D=1 (T = tangent triangle of the incircle, half-angle tangents t1<=t2<=t3, l_i sides, h_i altitudes, w_i = width of K in direction theta_i normal to side i, f(x)=x-sin x, loss = pi-p = int g):
1. window lemma: g>=1-cos(a_i-|t|) near theta_i, cos a_i=w_i. Loss is convex in w. 2. chord bound: w_K<=w_T.
3. pair constraint w1/sin al2 + w2/sin al1 <= l3+1. 4. triple constraint sum l_i w_i <= r*per+Fermat(T) (regime r>=sqrt3/6).
5. l3<=1: p<=p(T)<=isosceles. 6. near-strip: 1-parameter case split on pair constraint, settles all r<=0.2 numerically.
7. near isosceles: scaling argument, bound piecewise linear in l3. 8. rest: interval arithmetic in (r,t1,t2).

Progress: interval-arithmetic engine (scratch t-ineq/main4.cpp) verifies: regime r in [.2,sqrt3/6], t1>=.13, l3>1, outside the near-isosceles
set {l2/l3>=.95, l1/l3>=.72}; and regime r in [sqrt3/6,.38] outside max|l_i/mean-1|<=.08. Remaining: written lemmas for the near-strip region
(L1), near-isosceles region (linear-in-l3 bound), near-equilateral region, r>=.38, plus attainment and filling of the diagram.
