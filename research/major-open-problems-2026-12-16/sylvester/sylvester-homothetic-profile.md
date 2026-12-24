# Two reductions for asymmetric 3D Sylvester–Blaschke on homothetic sections

Write m(K)=E Vol(conv(X₁,…,X₄))/|K| for iid uniform points in a full-dimensional compact convex body. The target tetrahedron inequality remains open in general, and is not proved below for all homothetic profiles. Here are two exact reductions (the second is not an RS movement), one exact barrier to profile localization, and a high-skewness corollary.

## 1. Each fixed homothetic profile reduces to a standard triangle with axis through a vertex

Let B be any planar convex body and let f≥0 be a nonzero continuous concave function on a nondegenerate interval I. Assume 0∈B and form

    K(B,f)={(f(z)x,z): z∈I, x∈B}.

This is convex by concavity and 0∈B; its volume is |B|∫_I f². Angled affine axes are removed by an affine shear. For a genuine convex body with homothetic sections about an affine axis and nonaffine f, the condition 0∈B is automatic: if at some intermediate height f strictly exceeds the linear interpolation of two values, convexity gives cB⊆B with 0<c<1, and iteration gives 0∈B. If f is affine, translating B to contain zero is itself a shear.

**Claim.** For each fixed f, m(K(B,f))≤m(K(Δ,f)) where Δ=conv{0,e₁,e₂}. No symmetry, regularity, or assumption about number of faces of B is needed.

For a two-sided planar RS movement of B parallel to unit vector e, let β be the continuous speed on the projected line e⊥. Subtract its value at the projected origin, a uniform translation, so the origin remains in B_s. The exact lifted map on K is translation along e by

    s f(z)[β(P_e x/f(z))−β(0)],

where x is the horizontal location and P_e denotes the one-dimensional projection perpendicular to e in that plane. At any apex f(z)=0 set the speed to zero, continuous since β is bounded. This speed is constant on each 3D e-line. Each horizontal section becomes f(z)B_s; hence the whole body is convex throughout the movement, and the e-line translations preserve volume and push uniform measure forward. For each ordered quadruple of points the signed determinant is affine in s (only the e-row changes). Thus m is convex along the lifted path.

For a polygon B with at least four genuine vertices, take one vertex v with neighbors u,w. Slide v parallel to u−w, fixing the remainder of the polygon. On the ear triangle the speed is the barycentric coordinate of v times the chosen signed velocity, and zero on the rest, so it is a continuous function of the signed distance to the line uw and is constant along e-chords. Both signs are allowed before hitting either first collinearity, and the limiting hulls have fewer vertices. The first stopping points on both sides are finite: the body always contains the fixed full-dimensional hull of the other vertices and keeps the same finite area, so v cannot go to infinity. Simultaneous collinearities do not cause trouble. The ear triangulation gives the claimed convex-hull movement up to those endpoints. Include the constant-speed subtraction above to retain 0∈B_s throughout.

By convexity choose one side with nondecreasing value along the whole segment from s=0 (choose a direction of nonnegative one-sided slope); iterate to get a triangle. For a general B containing 0 use polygonal approximants containing 0 and continuity of m under Hausdorff convergence of full-dimensional bodies.

At this point a triangle need not have its origin at the desired vertex. For an arbitrary triangle C, translations C−c with c∈C give a convex function of c for fixed f: along any affine line in the translation plane the 3D shift is s f(z)e, again a constant-speed movement on each e-chord with fixed volume. Each intermediate translation retains 0∈C−c. A convex function on the triangle attains its maximum at a vertex, so the origin can be taken at a vertex without loss for the upper bound. All such vertex-anchored triangles are linearly equivalent in the horizontal plane, and the horizontal linear map preserves the profile. Thus every polygonal approximation is compared to the *same* m(K(Δ,f)), giving the claim directly without selecting a convergent sequence of triangles.

The strict shadow statement, when useful, follows directly: a nonaffine continuous projected speed on a convex projected interior is nonaffine on some arbitrarily small interior ball. Otherwise local affinity patches to global affinity. At any intermediate time choose a small interior product neighborhood of the moving body above such a ball. Choose four projected points therein with three affinely independent and nonzero speed residual from their affine relation. Choose all four longitudinal coordinates equal in the product neighborhood. The signed determinant at that time vanishes but has nonzero time slope. Perturbing the quadruple yields a positive measure set with nonzero slope and a zero in the given time interval. Therefore m is strictly convex on any time interval with nonaffine speed. This argument controls the ordinary first moment (not only p>1). Restricting a lifted speed to one interior horizontal slice f(z)>0 preserves its planar nonaffineness.

The polygon basic movement and general RS convexity are classical: Campi–Colesanti–Gronchi, https://rendiconti.dmi.units.it/volumi/31/06.pdf; Ambrus–Böröczky, https://arxiv.org/pdf/1005.5024v2, Theorem 7 and §5. The actual fixed-profile comparison and origin-to-vertex step are the statements here; small-vertex special cases are not counted as new. Targeted searches did not locate this exact fixed-profile statement or the next straightening theorem; priority provisional.

## 2. One entire boundary can be straightened, preserving the width and increasing the mean

More generally, fix an interval of t≥0 with a(t)≤b(t), where a is convex, b concave, and the width l=b−a is not identically zero. Consider

    K={x≥0, y≥0, t=x+y in I, a(t)≤z≤b(t)}.
    K_flat={x≥0, y≥0, t=x+y in I, 0≤z≤l(t)}.

Both bodies are understood with closed boundary, and endpoints of zero 3D measure do not affect the proof. Then

    m(K)≤m(K_flat).                                                    (A)

The volumes coincide since the t-slice integration density is t l(t) dt. This is not a claim about arbitrary bodies with a prescribed projection; the uniform coordinate interval [0,t] independent of z conditional on t is essential.

In K(Δ,f), the vertical interval over t is the level interval {z:f(z)≥t}; these are nested. The lower endpoint a(t) is convex and nondecreasing, upper b(t) concave and nonincreasing. Thus (A) reduces the entire fixed-homothety family to one concave nonincreasing scalar width, on t∈[0,T]. The new comparison changes the original section profile f.

**Conditional determinant.** Condition on the ordered t-values 0<t₁<t₂<t₃<t₄ (almost surely distinct, and reordering does not affect absolute determinant). In each sample, x_i is uniform on [0,t_i], independent from z_i uniform on [a_i,b_i], and all samples are independent. In affine coordinates (t,x,z) the determinant is, up to global sign and volume factor, ∑ λ_i z_i, where λ_i are the signed minors formed from (1,t,x); ∑λ_i=∑t_iλ_i=0. Put m(t)=(a+b)/2, and subtract from it the affine interpolant at t₂,t₃. Denote the residuals at t₁,t₄ by A,B, so that the midpoint contribution is Aλ₁+Bλ₄. Let A₀,B₀ be the analogous residuals for the convex function −l/2; they are nonnegative. Since (−l/2)±m=a or −b are convex, and a convex function lies above its extrapolated chord on either side of [t₂,t₃], one has |A|≤A₀, |B|≤B₀. The independent centered z noises ξ_i have widths l_i and do not change on flattening. The quantity

    H(A,B)=E_{x,ξ}|Σ λ_i ξ_i + Aλ₁+Bλ₄|

is jointly convex and H(A,B)=H(−A,−B) by symmetry of the ξ_i. It is enough to compare the two corner choices H(A₀,B₀) and H(A₀,−B₀), and the first equals the flat case because its midpoint is l/2.

**Density reflection dominance.** Write X_i=x_i−t_i/2, with independent symmetric uniform laws. Orient the common sign of the minors so that

    λ₁=(t₄−t₃)X₂−(t₄−t₂)X₃+(t₃−t₂)X₄,
    λ₄=(t₃−t₁)X₂−(t₂−t₁)X₃−(t₃−t₂)X₁.

Hence the shared independent variables X₂,−X₃ enter both coordinates with positive coefficients; the 2×2 matrix is nonsingular (its diagonal product is strictly smaller than its off-diagonal product). Ignoring X₁,X₄ for a moment, the two-dimensional density at (u,v) is proportional to the product of the two independent densities evaluated after the inverse positive matrix. Each inverse row has opposite signs in its two positions, so for u,v≥0 the absolute values in each inverse coordinate are no larger at (u,v) than at (u,−v). Each factor is even decreasing on the positive half-line. Thus p(u,v)≥p(u,−v) initially. The density is centrally symmetric.

This reflection dominance survives the independent X₁ and X₄ noises, each a centered uniform convolution in just one coordinate. In fact D(u,v)=p(u,v)−p(u,−v) is odd in each coordinate (central symmetry gives oddness in u) and nonnegative in the first quadrant. Convolution in one coordinate with an even nonincreasing density ρ leaves the first-quadrant sign, because the convolution there pairs values at ±s with factor ρ(u−s)−ρ(u+s)≥0 for u,s≥0. Repeat in the second coordinate. The resulting p is the density of (λ₁,λ₄) and has the same dominance.

**Peakedness and aligned signs.** The two affine-dependence identities express (λ₂,λ₃) in terms of (λ₁,λ₄): if L₂,L₃ are the two affine interpolation functions at t₂,t₃, then

    λ_j=−L_j(t₁)λ₁−L_j(t₄)λ₄, j=2,3.

For either j the two coefficients have opposite signs, since t₁,t₄ lie on opposite sides of the chord. Thus for λ₁=u, λ₄=±v with u,v≥0, each of |λ₂|,|λ₃| is no larger in the aligned case + than in the opposed case −. Denote the corresponding z noises by N_±=Σ λ_i ξ_i. For every r≥0,

    P(|N_+|≤r) ≥ P(|N_-|≤r).

Here is an elementary justification. Convolution of two symmetric unimodal densities is symmetric unimodal: represent each as a nonnegative mixture of centered interval indicators by layer cake, and the intersection length of translated centered intervals decreases in absolute translation. This also extends to sums with degenerate centered variables. Holding the other independent noise variables fixed in law and averaging its shifted interval probability over a centered uniform of half-length h decreases the average when h increases: the integrand as a function of the shift is even nonincreasing by the same interval intersection argument. Increase the second and third uniform half-lengths separately to get the displayed peakedness.

For symmetric N, G_N(s)=E|N+s|=E max(s,|N|) for s≥0, by symmetry and the two-point absolute value identity. Hence G_N(q)−G_N(p)=∫_p^q P(|N|≤r)dr for 0≤p≤q (values at atoms do not matter). Set q=A₀u+B₀v and p=|A₀u−B₀v|. For λ₁,λ₄ sign-aligned, the difference between the two corner choices is G_{N_+}(q)−G_{N_+}(p)≥0. For sign-opposed it is the negative of G_{N_-}(q)−G_{N_-}(p), whose magnitude is no larger by peakedness. Reflection dominance of p(u,v) and central symmetry of the density therefore give H(A₀,B₀)≥H(A₀,−B₀). Average over the t-values to prove (A).

## 3. Exact obstacle to simple convex localization of the final profile

The remaining desired comparison is the tetrahedron bound for K_l={x,y,z≥0: 0≤x+y≤T, z≤l(x+y)}, for arbitrary nonnegative concave nonincreasing l. A tempting claim of convexity at fixed ∫t l is **false**. On [0,1] take

    l_λ(t)=(1−λ)(1−t)+λ/3, 0≤λ≤1.

All ∫t l_λ=1/6. For small λ>0, K_{l_λ} is obtained by clipping the tetrahedron z≤1−2λ/3−(1−λ)(x+y), x,y,z≥0, by x+y≤1. The clipped edge cap has volume O(λ²): its t-interval length is O(λ), its z-height likewise O(λ), and the remaining width t is uniformly bounded. Normalized m is uniformly Lipschitz in the measure of the symmetric difference for these nearby bounded bodies of volume bounded below (expand the four uniform integrations and the volume normalization). Thus m(K_{l_λ})=m(Δ³)+O(λ²). At λ=1 it is triangle×interval; its isotropic constant satisfies L³=(1/(6√3))/√12=1/36. The fixed-covariance comparison in sylvester.md gives m≤√5π/429<13/720−π²/15015=m(Δ³). Consequently for all sufficiently small positive λ the value lies strictly above the endpoint chord. This falsifies convexity, not quasiconvexity or the desired tetrahedron bound. Moving upper vertices at fixed t changes the conditional density t l(t) and is not a parallel-chord RS movement even if ∫t l stays fixed.

## 4. Near-maximal directional skewness wing

This is an existential asymmetric region, not a numerical threshold or a full result. For uniform X in K define Γ(K)=sup_{u≠0}|E⟨u,X−EX⟩³|/(Var⟨u,X⟩)^(3/2). Eitan, https://arxiv.org/abs/2110.14382, Theorem 10 with p=2,q=3 (also Theorem 3, k=3), already proves that its maximum over 3D bodies is the skewness 2√15/9 of the standardized Beta(1,3) cone marginal, with equality exactly for pyramids over planar convex bases. This is prior, not a contribution.

Every pyramid is a body of §1 with affine profile terminating at zero, so m≤m(Δ³). The inequality is strict unless the base is triangular, even for nonpolygonal bases, by combining the monotone polygon paths of §1 with the *strict full-neighborhood* simplex local maximum R206 (cf. [the local simplex proof](../../../results/discrete-geometry-and-tilings/r206-sylvester-volume-moments/PROOF.md)). Here is the compactness argument for the latter claim. Normalize each body by barycenter and positive definite covariance square root, and write d(K) for its Hausdorff distance to the compact orthogonal orbit of the normalized regular simplex. This is continuous in K and zero exactly for simplices. If K is a nonsimplex pyramid, choose a small radius 0<r<d(K) in R206's full strict normalized neighborhood. Approximate the base by polygons; their normalized pyramid bodies approach K. Each nondecreasing polygon path ends in a genuine tetrahedron and crosses d=r. The shell d=r is compact by Blaschke selection and has a uniform strict gap from the tetrahedral value: all bodies on it are in the local neighborhood, contained in a fixed ball and uniformly full-dimensional for small r. Hence each starting approximate value has this same uniform upper gap, which passes to K.

It follows that some ε>0 exists such that Γ(K)>2√15/9−ε and K not a simplex implies m(K)<m(Δ³). Otherwise take nonsimplex counterexamples K_j with skewness converging to the maximum. Put them in John position B⊆K_j⊆3B and take a Hausdorff convergent subsequence by Blaschke; volumes, m and Γ are continuous there, the latter by uniform convergence of second/third directional moments and uniformly positive variances. The limit is a pyramid with m≥m(Δ³), so by the preceding step a tetrahedron. This contradicts the strict R206 neighborhood for all sufficiently large j. Thus the result uses prior maximal skewness plus the fixed-profile comparison and strict near-simplex result, not a new skewness inequality.

For two-sided genuine bipyramids over arbitrary planar bases with the apex segment meeting the base, §1 applies to the tent profile and reduces to a triangular bipyramid, already covered by the established at-most-five-vertices Sylvester bound (Ambrus–Böröczky, discussion before Theorem 2, citing Dalla–Larman and Campi–Colesanti–Gronchi). This is a corollary of the reduction, not the main claim. Generic homothetic convex profiles, even after §2, still require a proof of the monotone scalar width case.
