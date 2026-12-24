# Crossover quantitative distance: deterministic proof strategy

Let α in (1/2,3/5], p=2α−1, d=n−1. For the original hourglass gauge (g(x)=|x|−α x_1^2/|x|), the transverse squared radius is
$$
 v(z)=1+p z^2-\frac{4α^2z^4}{(1+\sqrt{1+4αz^2})^2}.
$$
Completing the square,
$$
 v(z)=V_{max}-c\left(\sqrt{1+4αz^2}-\frac{α}{1−α}\right)^2,
 quad V_{max}=\frac{1}{4α(1−α)}=\frac1{1-p^2},
 quad c=\frac{1−α}{4α}.
$$
Its maxima are at ±h with h²=p/[4α(1−α)^2] and h≤2√p.

## Upper numerator
Clip the negative part of the expression being squared:
$$
 v_{cap}(z)=V_{max}-c\max\left(\sqrt{1+4αz^2}-\frac{α}{1−α},0\right)^2.
$$
The root is norm of (1,√(4α)z), so convex; the clipped term is nonnegative convex, and its square convex. Thus D={ (z,y): ||y||²≤v_cap(z)} is convex. It contains original T, agrees outside |z|≤h, and for |z|≤h original v(z)≥1. In fact D=convexHull(T): inside the waist D's points are vertical segments between ±h with the same transverse y, both endpoint slices reaching Vmax. Therefore T△D lies inside I=[−h,h] times the transverse annulus between radii 1 and r=√Vmax.

For p≤1/5, r≤Vmax≤1+2p². If d p²≤4 then r^d≤exp(2dp²)≤e^8, and |r^d−1|≤d(r−1)r^(d−1)≤2e^8 dp². Hence distance numerator ≤8e^8 d p²√p V_d, where V_d is transverse unit ball volume. All inequalities are finite-dimensional and uniform.

## Lower numerator
Take positive axial band [√p, 1.1√p] and annulus 1+p²/16<||y||≤1+p²/8. For z in that band, p≤z²≤5p/4 and the denominator above is at least 4; α²≤9/25. Thus
v(z)≥1+p²−(9/25)(25/16)p²=1+7p²/16.
The annulus is inside that slice, as (1+p²/8)²≤1+17p²/64. It is also inside the reflected slice. Translation z↦z−1.05√p sends band to |z|≤√p/20, so v(z)≤1+p²/400 while the annulus squared radius exceeds 1+p²/8; translated annulus is outside T. For any convex D, either one reflected endpoint is not in D, or their connecting segment contains the translated point in D. Thus slab is covered by T△D and two measure-preserving preimages. Its volume≥(√p/10)(d p²/16)V_d using b^d−a^d≥d(b−a) for b≥a≥1. Hence every convex competitor has distance numerator ≥d p²√p V_d/480 (outer measure, no measurability assumptions).

## Relative scale
For α=1/2+κ/√n, κ∈(0,1], n≥100, p=2κ/√n, d=n−1:
 d p²√p V_d = 4√2(d/n) κ²√κ V_d / n^(1/4).
If the mass of T lies between A V_d/n^(1/4) and B V_d/n^(1/4), where A,B>0 universal, we obtain lower relative distance ≥κ²√κ/(240B) and explicit convex fill upper ≤64e^8 κ²√κ/A. These are precisely Θ(κ^(5/2)) and yield the manuscript's two near-full-dimensional distance rates after substituting κ=λd/n or λ/n.

Source modules: CrossoverClip.lean (strict checked), CrossoverClipVolume, CrossoverClipLower, CrossoverDistanceScale, CrossoverDistancePhysical, CrossoverHull. Last five are strict candidates undergoing builds. The actual mass bounds and stochastic joint limits are handled in separate lanes. The normalization error in the original crossover paper eq.(3) is repaired by h' = √m h/D, not D h/√m.
