# Finite slope breaks for local maxima in the residual monotone profile family

This is a local structure theorem within the [reduced family](sylvester-homothetic-profile.md), not the original global conjecture. Section 5 gives an absolute bound on the number of breaks. We prove that if a normalized ordinary mean tetrahedron maximum is local **within** the family

    K_l={x,y,z≥0, t=x+y∈[0,T], z≤l(t)},

where l≥0 is nonzero, continuous, concave and nonincreasing, then l is piecewise affine with finitely many breaks, including no accumulation at either endpoint. Fix T during perturbations. Affine normalization of T or l(0) causes no loss because m is affine invariant; in particular arbitrarily varying l(0) is permitted before rescaling height back. The compact normalized class l(0)=T=1 therefore has an actual maximizing polygonal profile, not merely a sequence of polygonal approximations.

## 1. Shape derivatives and strong convexity of the potential

At this fixed K let V=|K|, μ be uniform probability, D the multilinear unnormalized tetrahedron volume, M=D(μ[4]), and
    A(x)=D(δ_x,μ[3])−5M/4,
    φ(t,z)=∫₀¹ A(ut,(1−u)t,z) du,
    a(t)=φ(t,l(t)).
The E_K A average is −M/4. Equivalently φ has strictly negative mean when (t,z) has density t/V on the subgraph of l. In particular φ takes a negative value somewhere.

The function A is convex and C^{1,1} on bounded sets, and strongly convex in a neighborhood of every boundary point of K, by the full-dimensional triple-base and shifted-plane argument in sylvester.md (no curvature premise). Thus φ is convex and C^{1,1}, and is locally strongly convex around each point (t,l(t)), including endpoints. For the last assertion take a compact arc of boundary points (ut,(1−u)t,l(t)), u∈[0,1], cover by finitely many neighborhoods with the preceding common lower Hessian bound after minimizing the constants. For sufficiently small moves in (t,z), the corresponding move in each copy lies entirely in one such neighborhood, using a Lebesgue number on the compact arc. The linear map (t,z)↦(ut,(1−u)t,z) has squared least singular value at least 1/2, uniformly in u. Integrate the local strong convexity inequality in u. Thus there are κ,C>0 for each such neighborhood with ordinary lower strong convexity and upper Taylor bound C||h||².

For any bounded variation profile l+εg remaining concave/nonincreasing for both signs, define the signed shell η=(1_{K_{l+εg}}−1_K)dx/V. Use the exact volume-normalized comparison numerator D((μ+η)[4])−M(1+η(ℝ³))^5. Its expansion at zero is
    (4ε/V) ∫₀ᵀ t a(t)g(t)dt
     +(2ε²/V) ∫₀ᵀ t φ_z(t,l(t)) g(t)²dt
     + O(ε² (∫₀ᵀ t|g(t)|dt)²) + o(ε²).                           (1)
The O coefficient in the quadratic term depends only on the fixed K and one fixed compact neighborhood for all competitors, not on g or its support. Indeed expand the multilinear determinant and the volume power; all terms with at least two shell factors are bounded using boundedness of continuous kernels and TV(η)=|ε|∫ t|g|/V. The single shell term integrates A, and expanding its integral on each vertical fibre gives the first and second displayed local terms, since dx dy=t dt du. For each fixed bounded g the remainder is o(ε²) by uniform C¹; no uniform small admissible ε over different g is needed. At a local maximum the linear term vanishes for a two-sided variation, and
    ∫ t φ_z g² ≤ C_K (∫ t|g|)².                                  (2)
The one-sided linear test applies similarly.

## 2. Active slopes and their moment conditions

Set ν=−l″ in the open interval, a positive locally finite measure. The right derivative at 0 is finite: since l is concave and nonincreasing, its forward slopes are bounded above by 0 and below near 0 by any fixed later secant within the interval. Put b=−l′(0+)≥0. For 0≤s<T let h_s(t)=1−(t−s)_+/(T−s). The exact positive representation is
    l(t)=l(T)+b(T−t)+∫ (T−s) h_s(t) dν(s).
Indeed integrate the distributional derivative twice and use the limit at T; in particular ∫(T−s)dν(s)<∞ even when l′ tends to minus infinity there.

Adding a positive multiple of any h_s, or of the constant one, preserves concavity, monotonicity and nonnegativity. The first variation gives ∫t a h_s≤0 and ∫t a≤0. For the height dilation g=l the normalized functional is constant, giving ∫t a l=0. The representation and these nonpositive signs show that the continuous function
    G(s)=(T−s)∫ t a(t)h_s(t)dt
        =(T−s)∫ t a(t)dt−∫_s^T t a(t)(t−s)dt
satisfies G≤0 and is zero on S=supp ν within (0,T). On (0,T) it is C² with G″(s)=−s a(s). At an interior zero G′=0. Thus for any s_i<s_j in S,
    ∫_{s_i}^{s_j} t a(t)dt=0.                                     (3)
This is the gap needed below (the zero first-moment identity with an extra t also follows, but is not needed). If S has an accumulation s*, possibly 0 or T, then a(s*)=0 by continuity and the weighted zero averages. On any one side with infinitely many support points, every sufficiently small adjacent pair interval has both signs of a or is identically zero. In particular a strictly monotone sign around s* on that side, or a locally strongly convex a, is impossible. A strongly convex real function has at most two sign changes and cannot be identically zero on a nontrivial interval.

## 3. Admissible nearby tents and all finite-slope accumulations

For three distinct ordered points s₁,s₂,s₃ in S, let g be the continuous piecewise affine tent, zero outside [s₁,s₃], with value 1 at s₂. This g need not itself preserve concavity both ways, but the necessary inequality (2) holds for it by approximation. Choose three disjoint shrinking neighborhoods J_i of the distinct s_i with 0<ν(J_i)<∞, and define ω_i=ν|_{J_i}/ν(J_i). Let q_i be the means of the ω_i. The two relations ∑ c_i=∑ c_i q_i=0 have the tent second derivative coefficients for a normalized tent peaking at q₂ over [q₁,q₃]:
    c₁=1/(q₂−q₁),  c₃=1/(q₃−q₂),  c₂=−c₁−c₃.
Set σ=∑ c_i ω_i and g_J(t)=∫(t−s)_+ dσ(s). Both moment cancellations force g_J and its derivative to vanish outside the convex hull of the three neighborhoods. Each σ has a bounded density with respect to ν (finite though it may be large), so l+εg_J stays concave for sufficiently small signed ε. It stays nonincreasing because its slopes match l outside the supporting hull and are nonincreasing inside it; it stays nonnegative because its endpoint values are unchanged and it is concave. The g_J converge uniformly to g by weak convergence against the compact equicontinuous hinge family and convergence of the coefficients (the s_i are fixed distinct during this limit). Therefore (2) holds for g by continuity. This justifies using a tent without any assumption that curvature has atoms at the three knots.

If s* has a finite local slope bound for l, consider φ_z(s*,l(s*)). It cannot be negative: by continuity it would remain negative near the relevant graph, so composition of local strong convexity of φ with concavity of l makes a locally strongly convex there. To see the latter, compare the chord-average height to the graph height, which is above the average, and use φ_z<0 along the short vertical segment. This contradicts (3). If φ_z=0, Lipschitz l and the C^{1,1} Taylor bound give
    a(t)=φ_t(s*,l(s*))(t−s*)+O((t−s*)²).
If φ_t≠0 this forbids the necessary weighted-zero intervals on the accumulating side. If φ_t=0 as well, convexity would make φ attain its global minimum 0 at this point, contradicting its negative mean. Thus φ_z strictly positive there. For a tent supported in a sufficiently short interval nearby, the left side of (2) is at least c∫ t g², whereas by Cauchy–Schwarz the right is at most C_K(∫_{support} t dt)∫ t g², a contradiction. This handles the lower endpoint (the slope is finite as in §2), interior accumulations, and the upper endpoint if its slope is finite.

## 4. Upper endpoint with an infinite-slope graph

Suppose s* = T and l′(t)→−∞. Set δ=T−t and w(t)=l(t)−l(T). Then w/δ→∞, with w≥0 nonincreasing in t. The same strict convexity comparison rules out φ_z(T,l(T))<0, without any Lipschitz assumption on l. If φ_z>0 the preceding short-support test applies. It remains to consider φ_z=0. Strong convexity gives
    a(t)≥−φ_t(T,l(T)) δ + c(δ²+w²).
Thus φ_t≤0 would contradict (3), so put d=φ_t(T,l(T))>0. The C^{1,1} upper Taylor bound gives
    a(t)≤−d δ+C(δ²+w²).
For any s_i∈S sufficiently close to T choose any s_j∈S to its right. Applying (3) and absorbing the δ² term via δ_i small then gives
    C w(s_i)² ∫_{s_i}^{s_j} t dt ≥ (d/2)∫_{s_i}^{s_j} t δ dt
                                       ≥ (d δ_i/8)∫_{s_i}^{s_j} t dt,
since s_i≥T/2 and the unweighted mean of δ is at least δ_i/2. Hence w(s_i)≥c₁√δ_i uniformly at these support points. Along the graph near T, strong convexity in z at fixed t=T and Lipschitz transport in t give
    φ_z(t,l(t))≥c₂ w(t)−C₂ δ ≥ c₂ w(t)/2.
The last step uses w/δ→∞, so it holds for *all* t close to T.

Choose three such support points s₁<s₂<s₃, δ_i=T−s_i, and use their tent g as in §3. Let L₁=s₂−s₁ and L₂=s₃−s₂. If L₁≥L₂, on the left interval concavity gives w(t)≥w(s₁)(1−(t−s₁)/L₁); integrating g²w yields at least L₁ w(s₁)/12. If L₂≥L₁, then δ₂≥δ₁/2 (L₁≤L₂≤δ₂), so w(s₂)≥c₁√(δ₁/2). On the right interval concavity gives w≥w(s₂)g, contributing at least L₂w(s₂)/4. In both cases t≥T/2, ∫g²=(L₁+L₂)/3, and the nonnegative weighted local term in (2) is at least a constant times √δ₁∫t g². The pair term is at most C_K T δ₁ ∫t g² by Cauchy–Schwarz, impossible for s₁ sufficiently close to T. Thus no upper-endpoint accumulation exists.

The full S is therefore finite by compactness of [0,T]. l is affine on all complementary intervals. For the existence of a maximal profile in the normalized family, set T=1 and scale z to l(0)=1. Then 1−t≤l(t)≤1; the bodies are between one fixed tetrahedron and one fixed triangular prism. The class is closed under full-dimensional Hausdorff limits: projections to (t,z) converge and preserve the compact convex hypograph and the normalization (the intercepts t=1 and z=1 are fixed support values). The interval in x at fixed t,z is fixed, so the lift is also closed under limits (approximate a base point and rescale x by the relative t values; at t=0, x=0). Endpoint continuity follows from concavity and closedness of the hypograph. Blaschke selection and continuity of m give existence. The theorem applies to such a maximizer but does not identify it. The next section supplies a uniform bound on the number of slope breaks. Novelty not screened beyond the shape-variation literature underlying sylvester.md.


## 5. An absolute bound on the number of breaks

The previous finite-break conclusion can in fact be made uniform over local maxima in the normalized profile class T=l(0)=1. The bound is absolute but not optimized. We write the argument to preserve the geometric criterion, rather than assert an effective small count.

All K under consideration contain the fixed coordinate tetrahedron and are contained in the fixed triangular prism. Thus M is bounded below by a positive number (restrict the four integrations to the tetrahedron and use the common volume upper bound). On one fixed neighborhood of the unit (t,z)-square, the C^{1,1} bound for φ and the strong convexity constant can be chosen uniformly. For the former, the translated-product estimate for ∇ψ in sylvester.md is uniform for convex K in the compact sandwich: all sections along a translation are intervals, all projections are bounded, |K| is bounded below, and the gradient kernel is bounded on a fixed compact. For the latter, restrict all three base points to one fixed ball B inside the tetrahedron. That contribution is (|B|/|K|)^3 ψ_B, with everything else convex. The fixed ball potential is locally strongly convex at every bounded x, by the same shifted-plane proof (the open band of hyperplanes through x that cut B is nonempty for every x, not only boundary points); finitely many neighborhoods on a larger fixed compact box give a uniform positive lower bound. Averaging in u preserves this bound on φ as in §1. Thus take a common positive vertical strong-convexity constant κ, gradient Lipschitz constant L≥κ, and pair bound C_K≤C_* in (2).

Let the interior slope breaks be ordered. For any two **consecutive** breaks s_i,s_{i+1}, l is affine on their intervening interval. So a(t)=φ(t,l(t)) is strongly convex there. At both endpoint breaks, a≥0 since G≤0 has a zero local maximum there and G″=−t a. By (3) a has a negative value inside. Consequently the right derivative at s_i is strictly negative and the left derivative at s_{i+1} is strictly positive. In particular at a middle break (one with breaks on both sides) the jump in a′ is strictly negative. It equals φ_z times the strictly negative jump of l′, so φ_z>0 there; and φ_t=a′_−−φ_z l′_−>0 there because a′_−>0 and l′_−≤0.

At such a knot v=(t,l(t)), φ(v)≥0. There is some p in the subgraph with φ(p)≤−M/4 by the negative mean. Convexity gives ∇φ(v)·(p−v)≤φ(p)−φ(v)≤−M/4. The common bound on distances and lower bound on M give a uniform lower bound c₀>0 on |∇φ(v)| at every such knot.

We show that no five consecutive slope breaks have arbitrarily small diameter in their (t,l(t)) graph coordinates. Use the middle three of the five as s₁<s₂<s₃, so each is a middle break. Let θ>0 be a small constant chosen to have θ<c₀/4 and c₀/(6θ)≥max(1,2L/κ). If the cluster diameter is at most ε, the graph between s₁,s₃ is within at most 2ε of its center knot s₂, by monotonicity of t and l. Choose ε small so gradient differences there are ≤θ/2 and ≤c₀/6. If φ_z at s₂≥θ, then φ_z≥θ/2 over the tent support and (2) is impossible when 2C_*ε<θ/2 by Cauchy–Schwarz. Otherwise φ_t≥c₀/3 across that graph (the center has φ_t>0, |∇φ|≥c₀, φ_z<θ), and φ_z≤2θ there. For each of the two intervals, with left and right endpoints a,b, write h=b−a and m=−l′>0. The negative right derivative of a(t) at the left knot gives m φ_z(a,l(a))>φ_t(a,l(a))≥c₀/3, so m≥c₀/(6θ). Along this segment, for a≤t≤t′≤b, vertical strong convexity followed by horizontal Lipschitz transport yields
    φ_z(t,l(t))−φ_z(t′,l(t′)) ≥ (κm−L)(t′−t) ≥ κm(t′−t)/2.
In particular φ_z stays positive, since its right endpoint value is positive. Also the drop from the left value is at most 2Lm(t−a), because m≥1 and the graph is affine.

Choose a small fixed u₀>0 with 2L u₀²≤c₀/6. On the first half of either edge, if m√h≥u₀, the lower bound using the right positive endpoint gives φ_z≥κu₀√h/4. If m√h<u₀, the left endpoint has φ_z>c₀/(3m) and the drop along the edge is ≤2Lm h, so φ_z≥c₀√h/(6u₀). Thus φ_z≥c₁√h on that first half, and nonnegative elsewhere on both edges, for a uniform c₁>0.

Apply this to the longer of the two edges (length h), using the tent g of §3. On the quarter segment with relative parameter [1/4,1/2] of that edge, g≥1/4 regardless of whether the edge is to the left or right of the peak. Also t≥t_max/8 there, where t_max=s₃: the whole support has length at most 2h, and on this quarter t≥a+h/4. Hence that quarter contributes at least (1/1024) of ∫_{s₁}^{s₃} t g². From (2),
    (c₁√h/1024)∫t g² ≤ C_*(∫t|g|)² ≤ 2C_* h∫t g²,
which fails for h≤ε sufficiently small. This proves a uniform positive minimum diameter ε of any cluster of five consecutive breaks.

The increasing t and nonincreasing l imply total graph length at most the sum of coordinate variations, at most 2. Group nonoverlapping consecutive quintuplets of breaks; each spans graph length ≥ε. There are at most 2/ε such groups, so the number of breaks is at most 4+10/ε. No numerical value for ε or viable enumeration of the resulting parameter space is claimed. The proof gives a bounded-dimensional extremal profile, not the claimed triangle sharpness, and does not imply a universal vertex bound for arbitrary Sylvester maximizers outside the homothetic-section reduction.
