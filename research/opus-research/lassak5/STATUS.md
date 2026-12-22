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
