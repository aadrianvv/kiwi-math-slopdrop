# STATUS: Dwyer's conjecture on the mean size of the Delaunay triangulation

*AI-generated research draft, not peer reviewed.* (22 December 2026)

**State: complete proof found on paper, now being checked and written up; literature check running.**

Source: Dwyer, DCG 6 (1991), p. 365. (2.3) is only the number ES_n of d-simplices, fixed n, uniform in the unit ball.

Plan of proof (all convex bodies, all d >= 2, error O(n^{1-1/d} log n)):
1. For a ball B(z,r), z outside K, p nearest point of K, t=|z-p|, u=(z-p)/t: K∩B = {x in K: |x-p|^2+2t u.(p-x) <= H}, H=r^2-t^2.
2. Lift to the paraboloid: K∩B is the shadow of the cap {|x|^2<=y<=l_B(x)} of a convex set in R^{d+1}, of volume between HV/(d+1) and HV, V=|K∩B|.
3. Packing/covering lemma (self-contained, Macbeath-type): balls with V~s, H~H0 have their K∩B covered by O(|W|/s) sets of volume O(s), W = union of the K∩B, inside a boundary layer of width O(s^{1/d}).
4. If H >= 2 diam^2, K∩B is comparable to a halfspace cap of K, same lemma in K. Only O(log 1/s) dyadic classes of H remain, since H >= c s^{2/d}.
5. Sum against exp(-nV): O(n^{1-1/d} log n) simplices with circumcentre outside K. Centres in K: V >= c r^d.
6. Coupling with the Delaunay complex of the Poisson process on all space gives the constants for every k-face number; de-Poissonise by the add-one cost.
