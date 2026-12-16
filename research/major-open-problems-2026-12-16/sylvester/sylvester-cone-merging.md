# Pointwise Sylvester inequality for one-relation cones

The argument proves a stronger conditional comparison for this family, not the general Sylvester–Blaschke problem. Ordinary simplex maximality for polytopes with at most two more vertices than their affine dimension is not claimed as new. The capped-power identity below also gives a comparison for repeated lower bounds without a simpliciality assumption.

## 1. The pointwise inequality

Let C be a closed, full-dimensional pointed convex cone of rank d (i.e. dimension d), and w an interior point. Define

    A_C(w)=∫_{Σ₁ᵈ yᵢ=w, yᵢ∈C} |det(y₁,…,y_d)| dy₁⋯dy_{d−1},
    B_C(w)=∫_{Σ₁^{d+1} yᵢ=w, yᵢ∈C} dy₁⋯dy_d.

In both integrals the final row is determined by the sum and no surface-measure factor is used. The domains are bounded since [0,w] in a pointed closed cone is bounded. Both quantities scale by |det T|^d under the simultaneous linear change (C,w)↦(TC,Tw).

Let m_{d−1} denote the expected normalized simplex volume in a (d−1)-simplex, with d independent uniform points. Write κ_d=d^d m_{d−1}. For the positive orthant with w=1 every column ranges independently over the coordinate simplex on d or d+1 entries, of volume 1/(d−1)! or 1/d! respectively. The absolute determinant of the first matrix has expected value m_{d−1} under normalized column measures by the barycentric determinant formula. Thus A_C=κ_d B_C for every simplicial cone by linear covariance. The same equality, with both sides zero, holds on the boundary or outside such a cone.

**Theorem.** If C has d+1 extreme rays and is polyhedral, then

    A_C(w) < κ_d B_C(w)                                                  (1)

for every interior w. For a four-dimensional cone the constant is 256(13/720−π²/15015). A first concrete example, for every ε>0 without a restriction ε<1, is C={x∈ℝ⁴₊: x₄≥ε(x₂−x₁)}. The proof is by merging lower bounds, not by a common stochastic-matrix coupling.

Multiplying by exp(−h(w)) and integrating in w for h in the interior of the dual cone gives the ordinary simplex inequality for the normalized section K=C∩{h=1}. Indeed its ratio of Laplace transforms is d^d M₁(K) by writing y=(r,rx), x∈K in slice coordinates, using ∫₀^∞ r^{d−1}e^{−r}dr=(d−1)! and accounting for one extra factor r per row of the determinant. The result (1) is pointwise before this integration.

There is also an exact probabilistic interpretation: for Y=(y₁,…,y_{d+1}) uniform in the latter sum slice, A_C/(d^d B_C) is the probability that its last row belongs to the positive span of its first d. To see this, outside the null locus of singular first d rows write y_{d+1}=Σ λᵢ yᵢ with λᵢ≥0, and set zᵢ=(1+λᵢ)yᵢ. Equivalently from Σ zᵢ=w let yᵢ=sᵢ zᵢ for i≤d and y_{d+1}=Σ(1−sᵢ)zᵢ, with 0<sᵢ<1. The Jacobian for (z₁,…,z_{d−1},s₁,…,s_d)↦(y₁,…,y_d) is |det(z₁,…,z_d)| ∏ sᵢ^{d−1}: factor sᵢ from each row block then add the first d−1 output blocks to the last and expand the resulting block determinant. Integration in s gives the stated probability.

## 2. A lower-bound merging identity

In fixed dimension d consider coordinates x∈ℝᵏ, z∈ℝᵠ and ℓ nonnegative spectator coordinates, k+q+ℓ=d. Let D⊂ℝᵏ be a closed convex cone and γ:D→[0,∞) a lower semicontinuous convex positively homogeneous function, finite on D. Suppose the cone

    C={x∈D, z_j≥γ(x) for 1≤j≤q, spectators≥0}

is pointed and full-dimensional. For w=(a,b,c) in its interior define C′ in the same dimension by keeping only z₁≥γ(x), with z₂,…,z_q constrained merely to be nonnegative. This is again pointed: any line has all z and spectator coordinates zero and γ=0 on both directions, already contradicting pointedness of C. Let w′(u)=(a,u,1,…,1,c) with q−1 ones. There exists a positive measure ν depending only on d and b such that

    A_C(w) ≤ ∫ A_{C′}(w′(u)) dν(u),        B_C(w)=∫ B_{C′}(w′(u)) dν(u).       (2)

Use the convention A=B=0 if the indicated data are infeasible or on the boundary. In particular (1) with a weak inequality transfers from C′ to C.

Set b_*=min b_j>0. The scalar identity needed is

    W(t)=∏_{j=1}^q (b_j−t)_+^d = ∫ (u−t)_+^d dν(u),                  t≥0.   (3)

For q=1 take a point mass at b₁. In general set P(t)=∏(b_j−t)^d on 0≤t≤b_*. The measure has an atom of mass (−1)^d P^{(d)}(b_*)/d! at b_*, and density (−1)^{d+1}P^{(d+1)}(u)/d! on (0,b_*). Both are nonnegative by Leibniz's formula. The first d Taylor coefficients through order d−1 at b_* vanish; Taylor's integral remainder from the right endpoint gives (3), also at and beyond b_*. For 0≤t<b_* the probability dν_t=(u−t)_+^d dν(u)/W(t) satisfies, by differentiation,

    ∑_j 1/(b_j−t)=E_{ν_t} 1/(u−t).                                    (4)

Only u>t contributes. The endpoint at t=b_* will not be differentiated.

For m=d or d+1 rows, fix all x rows in D summing to a, and all nonnegative spectator columns summing to c. Put g=(γ(x₁),…,γ(x_m))ᵀ, t=Σ g_i. The z columns are independent within this fiber and have form

    z_j=g+L_j v_j,        L_j=b_j−t,

where v_j are uniform on the nonnegative m-entry simplex of sum one. The measure factor is ∏_j L_j^{m−1}/((m−1)!)^q. Infeasible or zero-length fibers t≥b_* contribute zero (Lebesgue measure in the free rows). This argument uses the first m−1 entries of each column as coordinates, so there is no tilted-hyperplane Jacobian. For m=d+1 the resulting B weight is exactly W(t)/(d!)^q, and (3) gives the equality in (2) by Tonelli.

For m=d let H be the determinant of the d-by-d matrix with the fixed x and spectator columns and the q columns v_j in their original positions. Let H_j denote its determinant when v_j is replaced by g. Every term involving two such replacements vanishes; hence after multiplying by the fiber measure the integrand of A is exactly

    W(t)/((d−1)!)^q · E_v | H+∑_j L_j^{-1} H_j |.                      (5)

Put s=Σ_j L_j^{-1}. Convexity first gives

    E_v |H+∑_j L_j^{-1} H_j|
        ≤ ∑_j (L_j^{-1}/s) E_v |H+sH_j| = E_v |H+sH₁|.

Indeed permuting v-columns preserves their product distribution and multiplies the two matched determinant terms by the same sign. Applying (4) and convexity in s once more gives

    E_v |H+sH₁| ≤ E_{u∼ν_t} E_v |H+(u−t)^{-1}H₁|.

Multiply by W(t) and use (3). For C′ the first z column is g+(u−t)v₁ and all remaining z columns are v_j, so this last expression is exactly the mixture of C′ integrands. Integration over the fixed x and spectator columns gives (2). In particular this proof covers unequal b_j, coincident shortest lengths, and the truncation of the feasible interval at the smallest b_j.

## 3. Normal form and strictness

For d+1 extreme rays in rank d there is a unique linear relation up to scale. Rescale its nonzero rays positively so that

    ∑_{i∈P} r_i=∑_{j∈Q} r_j.

Write p=|P|, q=|Q|, and use the remaining zero-coefficient rays as spectators. Both p and q are at least two by pointedness and extremality. Omit one ray r₀ with 0∈P; the remaining d rays give linear coordinates. In the coordinates of §2, k=p−1 and D=ℝᵏ. A point with ray coefficients λ_i has x_i=λ_i−λ₀ (i∈P\{0}), z_j=λ_j+λ₀ (j∈Q) and the untouched spectator coordinates. Nonnegative coefficients exist exactly when z_j≥γ(x)=max(0,−x₁,…,−x_k) and the spectators are nonnegative. Thus C has the required common lower bound. For C′ the inequalities z₁≥0, z₁+x_i≥0, z_j≥0 (j≥2), and the spectator inequalities are d independent nonnegative coordinates. It is simplicial. This proves the weak form of (1).

To see strictness, write X for the d-by-k matrix of x rows. There is a relatively open set of X with column totals a for which t<b_* and [X,g] has rank k+1. The first condition holds near the equal-row matrix x_i=a/d by t=γ(a)<b_*. More explicitly give each of the first k+1 rows a small multiple of e₁,…,e_k,−∑e_i in order, put a in row k+2, and set further rows to zero. These rows exist since q≥2. Their sum is a, their t is γ(a) plus the small multiple, and the first k+1 rows of [X,g] have rank k+1. Both properties persist in a relatively open neighborhood by continuity.

Choose positive spectator columns of the required sums, and q−1 positive simplex columns, to extend [X,g] to a basis: at every step the positive columns of fixed positive sum span the whole ambient vector space. Now set v₁=v₂ equal to one of the chosen columns, assigning the others to v₃,…,v_q. Then H=0 and H₁=−H₂≠0, because the replacements give two signed orders of the same basis. The two quantities H+sH₁ and H+sH₂ have opposite signs. This persists in an open set of all columns of positive fiber measure even though the equality v₁=v₂ itself is a null event. Therefore the first convexity inequality in §2 is strict after integration. This proves (1).

For the example C={x∈ℝ⁴₊:x₄≥ε(x₂−x₁)}, take in §2 k=1, x=x₁−x₂, z₁=x₂, z₂=x₄/ε, γ(x)=max(0,−x), and spectator x₃. This applies equally for ε≥1. At w=1 the clipping is t<min(1,1/ε).

## 4. Equivalent exponential-bridge formulation

This is a reformulation of the still-open general pointwise inequality. Choose w as the vertical unit vector in coordinates in which C={(x,z):z≥h(x)}, x∈ℝ^{d−1}, with h finite, positive off zero and sublinear. This is possible by taking horizontal space in the kernel of an interior dual functional normalized on w. Put f=e^{−h}. Define

    I=∫_{Σ₁ᵈxᵢ=0}|det(x₁,…,x_{d−1})|∏_{i≤d} f(xᵢ) dx₁⋯dx_{d−1}.

Then A_C(w)≤κ_d B_C(w) is equivalent to

    I ≤ (κ_d/d²) f^{*(d+1)}(0).

Indeed multiplying A_C(tw),B_C(tw) by e^{−t} and integrating t>0 contributes (d²)! on both sides by homogeneity. In B the free vertical integrations give the convolution. In A, summing the rows into the last one leaves determinant factor t|det(x₁,…,x_{d−1})|. Integrating the vertical coordinates gives the factor d+Σ h(x_i) after extracting ∏ f(x_i). In the I integral, Σ h has mean d(d−1) by scaling all x coordinates, since (d−1)² variables and determinant degree d−1 contribute. Thus the resulting A integral is d² I. For d=4 the bridge constant is 16m₃.
