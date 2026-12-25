# The (perimeter, diameter, inradius) diagram of planar convex sets

*AI-generated research draft. It has not been peer reviewed. Part of the proof is computer-assisted (interval arithmetic in
double precision with outward rounding).*

**Source question.** L. Santaló (1961, *Sobre los sistemas completos de desigualdades entre tres elementos de una figura convexa
plana*) asked for a complete system of inequalities for each triple of the functionals area, perimeter, diameter, width,
inradius, circumradius of a planar convex set. The triple (perimeter p, diameter D, inradius r) is listed as unsolved in
A. Delyon, A. Henrot, Y. Privat, *The missing (A,D,r) diagram* ([arXiv 2005.05749](https://arxiv.org/abs/2005.05749): "several
Blaschke–Santaló diagrams (or complete systems of inequalities) remain unknown. To the best of our knowledge, this is the case for the
diagrams (A,P,D), (A,D,r), (A,r,w), (A,R,w), (P,D,r), (P,r,w) and (P,R,w)"), and as one of "the six unsolved diagrams" in
B. González Merino, *Narrowing the gaps of the missing Blaschke–Santaló diagrams* ([arXiv 2309.07772](https://arxiv.org/abs/2309.07772),
2023, §4). That paper gives the sharp lower bound for p and leaves the upper boundary open.

**Verdict: SOLVED (computer-assisted).** The upper boundary is determined, and with the lower one this describes the whole diagram.

## 1. Statement

Scale so that D = 1; then 0 < r ≤ 1/2. Put f(x) = x − sin x, which is increasing on [0,π], and

- S(r) = π − 2f(arccos 2r) = 2√(1−4r²) + 2 arcsin 2r;
- I(r) = 2 + b(r) for 0 < r ≤ √3/6, where b = b(r) ∈ (0,1] is the solution of ρ(b) = r, ρ(b) = (b/2)√((2−b)/(2+b));
- C(r) = π − 6f(arccos(r + 1/√3)) for √3/6 ≤ r ≤ 1 − 1/√3.

Let r\* = 0.263555… be the unique solution of S = I in (0, √3/6].

**Theorem.** Let K be a planar convex set with non-empty interior, diameter 1, inradius r and perimeter p. Then

| range of r | sharp upper bound for p | a set attaining it |
|---|---|---|
| 0 < r ≤ r\* | S(r) | disk of diameter 1 cut by a central strip of width 2r |
| r\* ≤ r ≤ √3/6 | I(r) | isosceles triangle with two sides 1 and base b(r) |
| √3/6 ≤ r ≤ 1−1/√3 | C(r) | Reuleaux triangle of width 1 cut by the sides of the concentric equilateral triangle of inradius r, its sides parallel to those of the triangle of the three corners |
| 1−1/√3 ≤ r ≤ 1/2 | π | any set of constant width 1 and inradius r |

and p ≥ 2√(1−4r²) + 4r arcsin 2r, with equality for the convex hull of a disk of radius r and a concentric unit segment.
Conversely every pair (r,p) between the lower and the upper bound is attained. So these inequalities are a complete system for (p, D, r).

At r = √3/6 the bound is 3 (equilateral triangle); at r\* it is 2.809987…, and the strip section and the triangle are both extremal there.
The last row (p ≤ π) and the inequality S for the class of sets of width ≤ 2r (Kubota) are classical, and the lower bound is
González Merino's Theorem 4.1. Uniqueness of the extremal sets is **not** claimed.

**Why r\* is unique.** b is convex in r (see 5.2), so I is convex; S is concave (S′ = 4√((1−2r)/(1+2r)) decreases). So I − S is convex; it tends to 0 at r = 0,
where its slope is 2 − 4 < 0 (ρ(b) ~ b/2), and it equals 3 − 2.864… > 0 at √3/6. It therefore has exactly one zero in (0, √3/6]. U below denotes the upper bound in the table; for
r ≤ √3/6, U = max(S, I). S, I, C are increasing.

## 2. The extremal sets have the stated data

*Strip section, triangle, constant width:* the first is immediate. The triangle (1,1,b) with b ≤ 1 has diameter 1, perimeter 2+b and inradius ρ(b). For the last row, Minkowski
combinations of the Reuleaux triangle and the disk have constant width 1 and inradius running continuously from 1−1/√3 to 1/2, and p = π by Barbier.

*Cut Reuleaux triangle.* Let P₁,P₂,P₃ be the corners, O the centre (|OP_i| = 1/√3), T_r the equilateral triangle with incircle rB about O and sides
parallel to those of P₁P₂P₃. As r ≥ √3/6, P_i ∈ T_r, so R ∩ T_r has diameter 1. The disk rB lies in R because r ≤ 1−1/√3, and in T_r, so the inradius is r.
Each side of T_r is at distance r+1/√3 from the opposite corner, so it replaces an arc of radius 1 and half-angle a = arccos(r+1/√3) by its chord. The perimeter falls by 3·(2a − 2 sin a). This gives C(r).

*Filling.* Let K have D = 1 and inradius r, let B ⊂ K be an incircle disk, centred at 0, and let [A,A′] ⊂ K be a unit segment. K₁ = conv(B ∪ [A,A′]) ⊂ K has
D = 1 and inradius r, and so has every (1−t)K + tK₁, because K₁ ⊂ (1−t)K+tK₁ ⊂ K. The perimeter changes linearly in t. Next, |A|, |A′| ≤ 1−r because dist(A,−rA/|A|) ≤ 1.

*[A,A′] meets B.* Otherwise let the segment be {(x,y): −s ≤ x ≤ 1−s}. If y > r, then s ≤ √((1−r)²−y²) < √(1−2r) ≤ 1−r and likewise 1−s < 1−r, so s > r and
1−s > r. The support lines of B through A that bound K₁ from the left-lower side have normal n = (cos φ, sin φ), |n| = 1, with n·A = r; at φ = π one has n·A = s > r, at φ = 3π/2 one has n·A = −y < r, so such a φ lies strictly between, and symmetrically for A′.
So B touches ∂K₁ only at points with normals in the open lower half plane, and B is not a largest disk of K₁, a contradiction. If the line of the segment has |y| ≤ r then, by the same estimate (s > 0, 1−s > 0: s ≤ 1−r and 1−s ≤ 1−r give s, 1−s ≥ r), the segment contains the point (0,y) ∈ B.

Conversely, for |y| ≤ r and |A|,|A′| ≤ 1−r the hull has diameter 1 and lies in the strip |y| ≤ r, so it has inradius r. The set of translates of [A,A′] satisfying these conditions is convex and contains the central position. Moving there keeps D and r and changes p continuously. So from any
K one reaches the lower extremal set through sets with the same (D,r). Applied to the upper extremal set this fills the interval.

*Lower bound (for completeness).* p(K) ≥ p(K₁) = 2πr + c(|A|) + c(|A′|), where c(ρ) = 2√(ρ²−r²) − 2r arccos(r/ρ) (the two caps are disjoint because [A,A′] meets B; |A| ≥ 1−|A′| ≥ r). c is increasing and convex, since c′ = 2√(1−r²/ρ²), and
|A|+|A′| ≥ 1, so p ≥ 2πr + 2c(1/2), which is the stated value.

## 3. Tools for the upper bound

Let D = 1, w(θ) the width of K in direction u_θ, so p = ∫₀^π w. The *loss* is π − p = ∫₀^π (1−w). For 0 ≤ w₀ ≤ 1 put

 P(w₀,t) = 1 − cos(a−t) for 0 ≤ t ≤ a := arccos w₀, and 0 for t > a.

**(W) Window lemma.** 1 − w(θ₀+t) ≥ P(w₀,|t|) whenever w(θ₀) ≤ w₀ and |t| ≤ π/2. *Proof.* w is the support function of K−K, which lies in the unit disk. If x = (x₁,x₂) is in the unit disk and x₁ ≤ cos a, then for 0 ≤ t ≤ a
the linear functional x₁cos t + x₂ sin t is at most its value cos(a−t) at the corner (cos a, sin a). ∎

∫₀^a P dt = f(a). So w(θ₀) ≤ cos a implies loss ≥ 2f(a). Write Kub(h) = π − 2f(arccos h), the resulting bound for p; Kub(2r) = S(r). For fixed t, P is decreasing and convex in w₀ (1−P is the support function of
{|x| ≤ 1, x₁ ≤ w₀}, which is concave in w₀). For 0 ≤ d ≤ a

 ∫₀^d P(w₀,t)dt = d − sin a + sin(a−d),  −∂/∂w₀ ∫₀^d P = (cos(a−d) − cos a)/sin a  (= tan(a/2) for d = a).  (3.1)

**Overlap.** For two windows with half-lengths a, a′ at distance α on the line, ∫min(P,P′) ≤ 2f(((a+a′−α)/2)⁺) =: 2f⁺(o). *Proof.* With φ(x) = 1−cos x for 0≤x≤π/2 and 0 for x<0, min(P,P′)(t) ≤ min(φ(a−t), φ(a′−α+t)) and the arguments have constant sum 2o; integrate. ∎
On the circle of directions mod π both distances α and π−α count.

**Contact triangle.** The incircle (radius r, centre 0) touches ∂K at points with normals whose convex hull contains 0. Two antipodal normals give w ≤ 2r in one direction, so
p ≤ S(r). Otherwise K ⊂ T for a triangle T circumscribed about the incircle, with outer normals u_i. Notation: angles α₁ ≤ α₂ ≤ α₃, t_i = tan(α_i/2), s_i = sin α_i, opposite sides ℓ₁ ≤ ℓ₂ ≤ ℓ₃,
altitudes h_i, vertices V_i, w_i = width of K in direction u_i = largest distance of a point of K from the line of side i. With x₁ = t₂t₃, x₂ = t₁t₃, x₃ = t₁t₂ (sum 1):

 h_i = 2r/(1−x_i), ℓ_i/per(T) = (1−x_i)/2, ℓ₃ = r(1/t₁+1/t₂), |T| = r²/(t₁t₂t₃).

Mod π the three directions divide the circle into arcs J₁, J₂, J₃ of lengths α₁, α₂, α₃, J_k lying between directions i and j ({i,j,k} = {1,2,3}).

**(H)** w_i ≤ h_i, w_i ≤ 1.

**(Ch) Chord bound.** On J_k, w(θ) ≤ w_T(θ) = ℓ_k sin(t+α_j), t = distance from direction i. ∫_{J_k} w_T = ℓ_k(cos α_i + cos α_j).

**(P) Pair constraint.** If α_i, α_j ≤ π/2 then w_i/s_j + w_j/s_i ≤ ℓ_k + 1. *Proof.* Use a coordinate x along side k with V_i = 0, V_j = ℓ_k. Side i passes through V_j, so a point of T with coordinate x has distance ≤ (ℓ_k−x)s_j from it. So the points realising w_i, w_j have
coordinates x_i ≤ ℓ_k − w_i/s_j and x_j ≥ w_j/s_i, and x_j − x_i ≤ D = 1. ∎

**(F) Triple constraint.** Σℓ_i w_i ≤ r·per(T) + F(T), F(T) = min_Q Σ|V_i−Q| (the Fermat length). *Proof.* w_i = r − P_i·u_i with P_i ∈ K, and Σℓ_iu_i = 0. ℓ_iu_i is the side vector rotated by a right angle; with v_i = V_i − Q and R this rotation,
−Σℓ_iP_i·u_i = ±[Rv₁·(P₂−P₃) + Rv₂·(P₃−P₁) + Rv₃·(P₁−P₂)] ≤ Σ|v_i|. ∎
If α₃ ≤ 120°, F² = ½Σℓ_i² + 2√3|T|; otherwise F = ℓ₁+ℓ₂.

**Reduction.** If some w_i ≤ 2r then p ≤ S(r) ≤ U(r) (S ≤ C is part of check L7). So assume all w_i > 2r. It must be shown that p ≤ U(r) for every T.

## 4. The engine (`engine.cpp`)

For a box of parameters (r,t₁,t₂) the program picks numbers w_i° ∈ (0,1), cut lengths d ≤ arccos w_i° such that the windows of i and j used inside J_k do not overlap, a multiplier μ ≥ 0, and possibly chord bounds on the middle part of J_k. These are heuristic choices (floating point), and any choice gives a valid bound:
by (W), convexity and (3.1), loss ≥ Σ_windows [∫₀^d P(w_i°,t)dt − G·(w_i−w_i°)] + chord parts, and the linear form ΣG_iw_i is bounded with (P) for the pair (1,2), or (F), multiplied by μ, plus Σ(G_i−μA_i)(w_i−w_i°) with 2r ≤ w_i ≤ min(1,h_i).
This is evaluated in interval arithmetic over the box and compared with U at the left end of the r-interval. In regime A a sharper version is tried first: the maximum over w_i ∈ [0,1] of the (concave) separated functions is enclosed exactly, the bound is a function of (t₁,t₂) plus μr; it is estimated by the mean value
theorem in (t₁,t₂) with the envelope gradient μ(∇(F/per) − Σw_i∇(ℓ_i/per)), and since C is concave it suffices to compare at both ends of the r-interval.

Results (both VERIFIED, no failed box):

- **B.** 0.08 ≤ r ≤ √3/6, t₁ ≥ 0.04, ℓ₃ > 1, T outside N := {ℓ₂/ℓ₃ ≥ 0.97 and ℓ₁/ℓ₃ ≥ 0.75}: p < max(S,I).
- **A.** √3/6 ≤ r ≤ 0.38, t₁ ≥ 0.05, T with max|e_i| ≥ 0.05, where e_i = 3ℓ_i/per − 1: p < C(r). (Boxes with Kub(h₃) < C are discarded, since w₃ ≤ h₃.)

## 5. Regime B: r ≤ √3/6

**5.1 ℓ₃ ≤ 1.** Then p ≤ P := per(T). If P ≤ 2 we are done. The numbers y_i = P−2ℓ_i satisfy y_i ≥ P−2 and Σy_i = P, so by concavity of log y₁y₂y₃ ≥ (P−2)²(4−P), and r² = y₁y₂y₃/(4P) ≥ ρ(P−2)². As ρ increases on [0,1], P ≤ 2+b(r) = I(r).

**5.2 Facts on I.** g(b) := (log ρ)′ = 1/b − 2/(4−b²) > 0 on (0,1], and ρ″/ρ = g²+g′ = (4/(4−b²))·[(1−b)/(4−b²) − 1/b] < 0. So ρ is concave, b(r) and I are convex, and r I′(r) = 1/g(b) increases with b.

**5.3 T ∈ N, ℓ₃ = λ ≥ 1.** Let T₀ = T/λ, with sides b, 1−η, 1 (0.75 ≤ b ≤ 1−η, 0 ≤ η ≤ 0.03), inradius r₀ = r/λ ≤ √3/6, angles as for T; ε = λ−1; E₁ = b(cos α₂+cos α₃), E₂ = (1−η)(cos α₁+cos α₃), E₃ = cos α₁+cos α₂, so p(T₀) = E₁+E₂+E₃. Let χ(α) = sin α·tan(π/4−α/2) = sin α(1−sin α)/cos α and χ_m = max χ(α_i). All α_i < π/2 (check L4).

On J₃ use windows 1 and 2 with w₁° = s₂, w₂° = s₁, whose half-lengths π/2−α₂, π/2−α₁ fill J₃ exactly. With w₁ = s₂(1+y₁), w₂ = s₁(1+y₂), (P) says y₁+y₂ ≤ ε and (H) says y_i ≤ ε. By convexity ∫_{J₃}w ≤ E₃ + χ(α₂)y₁ + χ(α₁)y₂ ≤ E₃ + χ_mε.
In the same way, if ℓ₂ = λ(1−η) ≥ 1, with the pair (1,3): ∫_{J₂}w ≤ cos α₁+cos α₃ + χ_m(ℓ₂−1). By (Ch) ∫_{J₁}w ≤ λE₁, and ∫_{J₂}w ≤ λE₂. Hence, with ε₁ = η/(1−η),

 p ≤ p(T₀) + ε(E₁+E₂+χ_m) for all ε ≥ 0; and for ε ≥ ε₁ the bound is piecewise linear, continuing from its value at ε₁ with slope E₁ + χ_m(2−η).

I is convex, so I(r) ≥ I(r₀) + ε r₀I′(r₀). At ε = 0 the inequality p(T₀) ≤ I(r₀) is 5.1. So by linearity it is enough that (i) the inequality holds at ε₁ and (ii) r₀I′(r₀) ≥ E₁+χ_m(2−η). Let b̃ = b(r₀). With C = b²/(4−2b−b²) + 0.03 + η and β = b − Cη, check L4 (condition 0) shows
that (b²−η²)(2−b−η)(2+β) − β²(2−β)(2+b−η), which vanishes at η = 0, has positive η-derivative. This means ρ(β) ≤ r₀, so b̃ ≥ β. Then (i) follows from (1−C) + (1/g(β) − E₁ − E₂ − χ_m)/(1−η) > 0 (condition 1; a factor η has been cancelled) and (ii) from condition 2.

**5.4 Near-strip triangles.** Let ω = 2r, b₀ = arccos ω, κ = 0.43, ℓ₃ > 1, and either ω ≤ 0.16, or ω ≤ 0.54 and t₁ ≤ 0.04. *Claim: p ≤ S(r).* From ℓ₃ > 1 and t₁ ≤ t₂: t₁ < ω. Put e_i = w_i − ω > 0. (P) for (1,2) becomes
 e₁/s₂ + e₂/s₁ ≤ 1 − ω(t₁+t₂)/2.
*Case 1: e₂ ≤ κs₁.* Use windows 2 and 3, at distance α₁, with cos a₂ = ω + κs₁ and cos a₃ = ω/(1−x), x = t₁(√(1+t₁²) − t₁) ≥ t₁t₂ (because t₂ ≤ t₃ means t₂²+2t₁t₂ ≤ 1). They do not overlap on the far side, as 2b₀+α₁ ≤ π follows from t₁ < ω. The overlap estimate gives
 loss − 2f(b₀) ≥ 2[f(a₂)+f(a₃) − f⁺((a₂+a₃−α₁)/2) − f(b₀)], the bracket vanishes at t₁ = 0 and has positive t₁-derivative (check L1).
*Case 2: e₂ > κs₁.* Then e₁ < s₂(1−κ−ωt₂/2), and e₂ ≤ h₂−ω = ωt₁(1−t₁t₂)/(t₂(1+t₁²)) forces t₂ < ω/(2κ). Use windows 1 and 3, at distance α₂, with cos a₁ = ω + s₂(1−κ−ωt₂/2), cos a₃ = ω/(1−X), X any upper bound for t₁t₂ (X = t₂² or t₂·min(t₂,ω) or 0.04t₂). Now loss − 2f(b₀) ≥ 2[f(a₁)+f(a₃) − f⁺((a₁+a₃−α₂)/2) − f⁺((a₁+a₃−π+α₂)/2) − f(b₀)],
positive by checks L2 (t₂ ≤ 0.05, derivative) and L3 (value). ∎ (Lowering a window's a_i only lowers the loss bound, so extreme values of w_i may be inserted.)

**5.5 Assembly.** r < 0.08: 5.1 or 5.4. 0.08 ≤ r ≤ √3/6: 5.1 if ℓ₃ ≤ 1; 5.3 if T ∈ N; engine B if t₁ ≥ 0.04. If t₁ ≤ 0.04: 5.4 for r ≤ 0.27, and for r ≥ 0.27 w₃ ≤ h₃ ≤ 2r/0.96 and Kub(2r/0.96) < I(r) (check L6). ∎

## 6. Regime A: √3/6 ≤ r ≤ 1−1/√3

Let θ = arccos(r+1/√3) ∈ [0,π/6], k = tan(θ/2) ≤ 2−√3. Target: loss ≥ 6f(θ). Normalise the mean side to 1: ℓ_i ∝ 1+e_i, Σe_i = 0, q = Σe_i², m = e₁e₂e₃, F the Fermat length in this unit. δ_i = 1−w_i. (F) says Σ(1+e_i)δ_i/3 ≥ 1−r−F/3. If f(â) = 3f(θ) and some w_i < cos â, the single window i suffices. So all w_i ≥ cos â.

**6.1 Dual point.** Let u_i = k(1+e_i), a_i° = 2 arctan u_i, δ_i° = 1−cos a_i°. As f(a_i°) − u_iδ_i° = −2g(u_i) with g(u) = u − arctan u, and g″ ≤ 2u,

 2Σ[f(a_i°) + u_i(δ_i−δ_i°)] − 6f(θ) ≥ 2√3k(1−F/√3) − 4Σ[g(u_i)−g(k)] ≥ M := 2√3k(1−F/√3) − 4k³(q+m).  (6.1)

If the six half-windows were disjoint this would be a lower bound for loss − 6f(θ), by convexity. Overlaps are charged separately. Put κ_k = (a_i°+a_j°−α_k)/2.

**6.2 Near-equilateral T: E := max|e_i| ≤ 0.05, all r.** All angles are < 120°, and 16|T|² = 3(1−2q−8m) gives F² ≤ 3−q−6m, so 1−F/√3 ≥ q/6+m. With |m| ≤ q^{3/2}/√54, k² ≤ 0.0718 and 1.5E² ≤ q ≤ 2E²:
 M ≥ 2kq(0.1450 − 0.2358√q) ≥ 2k·1.5E²·0.1283.

*Overlaps.* By f(0.76) > 3f(π/6), a_i ≤ 0.76, so only the distances α_k matter. Write a_i = a_i°+d_i. The exact form of f gives f(a_i) = f(a_i°)+u_i(δ_i−δ_i°)+X_i(d_i) with X_i ≥ 0, X_i(0) = X_i′(0) = 0 and X_i″(d) = sin a_i − u_i cos a_i = u_i cos d + sin d (a computation using u_i = tan(a_i°/2)). Since f⁺ is convex, 2f⁺((a_i+a_j−α_k)/2) ≤ f⁺(κ_k+d_i)+f⁺(κ_k+d_j). Thus
 loss − 6f(θ) ≥ M − Σ_{k, i≠k} Y_{ik}, Y_{ik} = sup_d [f⁺(κ_k+d) − X_i(d)].
Let κ = κ_k. If κ ≤ 0, Y ≤ 0, since X″ ≥ sin d = f″(d). If κ > 0 then for d < 0 the bracket is ≤ f(κ), and for d ≥ 0, X″(d) − f″(κ+d) ≥ (u_i−sin κ)cos d; with 1−cos d ≥ 0.475d² on [0,0.76],
 Y ≤ f(κ) + (1−cos κ)²/(1.9(u_i−sin κ)).
*Size of κ.* arctan is concave: a_i°+a_j° ≤ 2θ − e_k sin θ. The gradient of α_k in (e_i,e_j) is within 0.2 of −√3 in each entry (check L5), so α_k ≥ π/3+√3e_k−0.2(|e_i|+|e_j|). Hence κ_k ≤ (θ−π/6) + 1.1161e_k⁻ + 0.2E and Σe_k⁻ ≤ E. If some κ_k > 0 then κ_k ≤ 1.3161E ≤ 0.0659, θ ≥ 0.4577,
k ≥ 0.2329, u_i ≥ 0.2212, and Y ≤ (1/6+0.056)κ³ ≤ 0.2227κ³. By convexity Σ_kκ_k⁺³ ≤ (1.3161³+2·0.2³)E³ ≤ 2.296E³, so ΣY ≤ 1.023E³ ≤ 0.0512E², while M ≥ 0.0896E². ∎

**6.3 r ≥ 0.38, E ≥ 0.05.** If x₃ ≤ 0.154 then w₃ ≤ 2r/0.846 and Kub(2r/0.846) < C(r) (L7). Let x₃ ≥ 0.154. Cut the windows i, j in J_k at a_i°−κ_k⁺, a_j°−κ_k⁺; they are then disjoint (the cuts are non-negative: check L9 tests this at k(0.38), and |a_i°−a_j°| grows with k). By (3.1) the slope is u_i − (1−cos κ)/sin a_i° instead of u_i, so compared with (6.1) J_k costs at most
 2f(κ) + (1−cos κ)Σ_{i,j}(w_i°−w_i)/sin a_i°, κ = κ_k⁺.
As w_i ≥ cos â and â ≤ 1.45θ (L8; f(x)/x³ is decreasing, so the case r = 0.38 suffices), (cos a_i°−cos â)/sin a_i° ≤ (â²−a_i°²)/(2 sin a_i°) ≤ k[1.45²(1+u_i²)/(1+e_i) − (1+e_i)/(1+u_i²)] (use θ ≤ 2k and a_i° ≥ sin a_i° = 2u_i/(1+u_i²)). So
 (loss−6f(θ))/k ≥ 2√3(1−F/√3) − 4k²(q+m) − Σ_k{2f(κ_k⁺)/k + (1−cos κ_k⁺)Σ[…]⁺}.
For fixed T the right side decreases in k: q+m ≥ 0, κ_k and the brackets increase, and f(κ)/k increases because kκ′ = Σu/(1+u²) ≥ κ/2 (u ≤ 0.23) and f(κ) ≤ κ(1−cos κ)/2. So it suffices to take k = k(0.38) ≤ 0.147613; check L9 shows positivity for all T with x₃ ≥ 0.154, E ≥ 0.05. ∎

**6.4 Assembly.** E ≤ 0.05: 6.2. E ≥ 0.05: 6.3 for r ≥ 0.38; for r ≤ 0.38 engine A if t₁ ≥ 0.05, and if t₁ ≤ 0.05 then x₃ ≤ 0.05 and Kub(2r/0.95) < C(r) (L7). ∎

For r ≥ 1−1/√3, p ≤ π is trivial from w ≤ 1.

## 7. Computer checks

`sh run.sh` rebuilds and runs everything (about ten minutes). `lemmas.cpp` prints L1–L9 in the order case 1 (two lines) = L1, case 2 derivative = L2, case 2 value (two lines) = L3, near-isosceles 0–2 = L4, gradient ± = L5, then L9, Kubota with I = L6, Kubota with C = L7, f(0.76) and f(1.45a) = L8.
Expected last line: `ALL LEMMA CHECKS: VERIFIED`; each engine run ends with `VERIFIED total boxes N fails 0`.
In L4, α₃ < π/2 is enforced (the program fails if cos α₃ could be ≤ 0).

`lp_check.py` is an independent floating-point test. For given r and T the maximal perimeter is a linear programme in the support function. The maximum over T found by a local search agrees with U(r) within 1e-4 at 14 values of r between 0.05 and 0.41, with the predicted extremal triangles; the small positive excesses (at most 4e-5) are the discretisation error of the outer LP (at r = 0.29 the excess is 6e-6 for 480 directions and 3e-7 for 1920).

**State of the runs** (logs in `logs/`). `lemmas` (all VERIFIED) and engine B (818,621 boxes, no failure) were run from the sources in this folder. Engine A was completed (234,851 and 71,046 boxes, no failure) with an earlier build whose only difference is the two constants
ETA0 and B0, which are used in mode B only; the repeat of engine A from this folder was cut short after r = 0.2958, with identical output up to there. At 250 random parameter points the engine's bounds were also compared with the linear programme: the bound was never below it by more than 4.3e-5 for 480 directions, and at the three worst points this discrepancy decreases like 1/N².

**Assumptions of the computer part.** IEEE double arithmetic with +,−,×,/,√ correctly rounded (each result is widened by one ulp), and the C library's sin, cos, atan, acos accurate to 4 ulps (each is widened by 4 ulps).

## 8. What is not claimed

Uniqueness of extremal sets; anything on the other open triples (A,p,D), (A,r,w), (p,r,w), (A,R,w), (p,R,w).

**Literature.** Searched (December 2026): arXiv, OpenAlex, general web search including Zenodo and hexagonmath.org. No solution of (p,D,r) was found. The 2002 paper of Hernández Cifre and Salinas (*Some optimization problems for planar convex figures*) contains inequalities for this triple according to Delyon–Henrot–Privat, who list the triple as open; it could not be read, nor could Santaló's 1961 paper beyond citations of it.
The analogous maximal-area problem (strip section versus a smoothed nonagon) is Delyon–Henrot–Privat's; here a third family, isosceles triangles, appears.

## Remarks added after the review

An independent AI referee found **the theorem correct, conditional only on IEEE arithmetic and libm accuracy;
novelty is not established** ([report](../perim-review/REPORT.md)). Not human peer review. The edits below have
not been carried out in the text above.

1. **Statement.** The four families, the junction values and r* = 0.2635553227 check out. The referee's own linear
   programme over true polygons with D ≤ 1 (16 values of r, up to 400 random contact triangles each, plus
   refinement) never beats the bound; the closest approach is 4.5e-6 below it at r = 0.29. Off-centre strips,
   circular sectors and cut Reuleaux polygons also lose.
2. **Reduction: correct.** §§2–6 were rederived by hand, including §5.3, §5.4 and every constant in §6.2. The
   contact cases are complete, the regions meet without gaps, and all tight cases are handled analytically. The
   filling argument is valid: (1−t)K + tK₁ lies between K₁ and K, so D and r stay exactly constant. Wording
   repairs: L8 needs one more line; the monotonicity remark in §5.4 needs a better reason; the run status in §7 is
   out of date (see 3).
3. **Computation: fully rerun from the final files.** Lemmas L1–L9 all VERIFIED with output identical to the log;
   engine A from √3/6 to 0.31: 234,851 boxes, 0 failures; engine A from 0.31 to 0.3801: 71,046 boxes, 0 failures;
   engine B from 0.08 to √3/6: 818,621 boxes, 0 failures. Every per-interval line matches the author's logs, so the
   caveat about engine A coming from an earlier build can be removed. The commands were run one by one, not through
   run.sh. At 500 random points the engine's bound was never below the referee's LP. Sampled libm error is at most
   0.52 ulp, which supports the 4-ulp assumption but does not prove it. One blemish: a floating-point multiplier
   could come out near −1e-17 against a smallest margin of 1.3e-8; harmless; clamp it at 0.
4. **Priority: the main risk.** Hernández Cifre–Salinas 2002 (Zbl 1113.52005) could not be obtained. Its zbMATH
   summary says: "We determine the planar convex sets which have maximum or minimum area and perimeter when another
   two geometric measures are fixed", including "the pairs (d,r)…". Taken literally that covers this theorem.
   Against that, Delyon–Henrot–Privat cite the paper only for minimum area and "several interesting inequalities
   for (P,D,r)" and still list (P,D,r) as unknown; arXiv:2309.07772 also calls it unsolved but does not cite the
   2002 paper. **Quote the summary, describe the problem as "listed as open in 2020 and 2023", and make no
   priority claim until someone has read the 2002 paper.**
5. **Not checked:** uniqueness of extremal sets (not claimed), other compilers or platforms, the author's
   lp_check.py (read, not run); no second interval engine was written. Not reached: Crossref, Santaló 1961, the
   JIPAM papers.
