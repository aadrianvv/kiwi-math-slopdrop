# STATUS (working file, AI-generated draft, not peer reviewed)
Target: Lassak survey arXiv:2012.13652v3 Problem 5 (max perimeter of reduced spherical polygons, thickness w<pi/2).
Literature so far: Liu-Chang arXiv:2204.06317 proves only the minimum; no published solution of the maximum found yet.

## Route in progress
Chords v_i t_i ordered by rotation; phi_j angle between consecutive chords at crossing o_j; L = 2 sum F(phi_j).
1. phi_j <= pi/3 (equivalent to Liu-Chang Lemma 2.9 beta<=gamma).  F convex.
2. sum phi_j = pi + E; the poles of the chords trace a path from N to -N of length sum phi_j, and for any point p
   pi >= sum phi_j cos|p o_j|, i.e. E <= sum phi_j (1-cos|p o_j|).
3. M = max phi_j: sum F <= (pi+E) F(M)/M. So enough: E/(pi+E) <= 1 - F(M)(pi/3)/(M F(pi/3)).
4. half-chord offset s: sin 2s = sin w tan^2(phi/2); tan^2(F/2) = tan(w/2) tan s. Closed chain through the o_j of length 2 sum s_j.
Open: bound for E when M is close to pi/3 (near the triangle).
## Update 2 (proof plan that seems to work; numerics support the conjecture, E/(needed) <= 0.19)
- S(phi)=phi-(4/3)arccos sqrt(cos phi) (w=pi/2 slack) is a lower bound of the slack for every w<=pi/2 (proved by d/dw log F decreasing in phi).
  Want: E < sum S(phi_j).
- mu = total of all phi_j except the three largest. sum(pi/3-phi) over top three = mu-E.
- Regime mu small: parity of the gaps between the three largest; bad parity contradicts closure; good parity: all big pivots within
  |s_A-s_B|+2 sigma+gamma(...) of o_A, so E <= 1/2 sum phi_j r_j^2 with p=o_A.
- Regime mu large: closed o-polygon has length <= 2 sum s_j, lies in a cap of radius R=(1/2) sum s_j, E <= Phi(1-cos R).
- A-priori Phi<=1.036 pi (Phi<=pi+sum T_j<=sqrt3 pi, then iterate).
## Update 3
Centroid trick: p ∝ sum phi_i o_i gives pi <= ... (pi/Phi)^2 >= 1-V, i.e. Phi^2-pi^2 <= sum_{i<j} phi_i phi_j d_ij^2 (d_ij=|o_i o_j|).
d_ij bounded by "unrolling" the chain: d <= |alternating sum of s| + sum(rotation angle)*(distance).  Regime I (centroid) + regime II (cap) overlap numerically (max ratio 0.99 with crude constants, being improved).
Bad parity of the gaps still to be excluded by closure (planar: 120-degree angle at the odd vertex).
## Update 4: all steps of the plan pass numerically with margin
units s1=sqrt2/8; x=3tan^2(phi/2); X=sum x_j; three largest phi_1>=phi_2>=phi_3, rest total mu.
(II) X<=2.12: S(phi)>=0.0598(3phi/pi - x) termwise and E<=Phi(1-cos(s0 X/2)) => E<sum S.
(P) X>=2.12: odd gaps impossible by planar closure in a gnomonic chart. (I) even gaps: centroid + unrolling bound W, E<=W/(64 pi).
(P),(I) are inequalities in 4 variables: either analytic for mu<=0.2.. and a rigorous interval branch-and-bound beyond.
## Update 5: verify_boxes.py I and P both VERIFIED (interval branch and bound). Remaining: geometric numerical test of every lemma, literature, write PROOF.md
