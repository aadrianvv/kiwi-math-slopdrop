import KiwiLean.R412.ClippedGap

/-!
# R412 §7 (12): absorption at a separating long edge

An assigned point on the near side has zero projection on the long edge.
Thus its own edge score cannot exceed the largest competing path sum,
since the far side is suppressed. Charging the path to the comparison
point and the noises to the auxiliary vertex, then absorbing the latter,
gives the claimed C₂. No equality of perturbations on two copies is used.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412

/-- Absorption in (12). Δ is distance to the chosen auxiliary vertex,
δ to the forbidden point, and B the remaining deterministic edge score. -/
theorem absorb_forbidden {A k L T₀ B Δ δ : ℝ} (hk : 1 ≤ k) (hL : 0 ≤ L)
    (hT : 0 ≤ T₀) (hδ : 0 ≤ δ) (hΔ : 0 ≤ Δ) (hA : 0 < A) (ha : 2*(2*k+1)*L ≤ A)
    (hw : Δ ≤ max (2*k*T₀*δ) B)
    (hc : A*B ≤ 2*A*k^2*T₀*δ + (k+1)*L*Δ) :
    Δ ≤ 100*k^2*(1+T₀)*δ := by
  have hk' : 0 ≤ k := by linarith
  have h₁ : 2*k*T₀*δ ≤ 4*k^2*T₀*δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hT) hδ
  have h₂ : Δ ≤ 4*k^2*T₀*δ := by
    rcases le_max_iff.mp hw with hh|hh
    · exact hh.trans h₁
    have hh' : 2*(k+1)*L ≤ A := by linarith [mul_nonneg hk' hL]
    apply le_of_mul_le_mul_left _ hA
    linarith [mul_le_mul_of_nonneg_left hh hA.le,mul_le_mul_of_nonneg_right hh' hΔ]
  exact h₂.trans (mul_le_mul_of_nonneg_right (by
    linarith [sq_nonneg k,mul_nonneg (sq_nonneg k) hT]) hδ)

namespace SplitTree

variable {V E J : Type*} (T : SplitTree V E) [Fintype E]
  {o : V} {leaf : J → V} {e g : E} {x : E → ℝ} {p : V → ℝ}
  {A L B k T₀ Δ δ : ℝ}

/-- Projection vanishes on an entire competing edge, including both ends. -/
theorem near_projection (hg : T.inSide e false g) (t : ℝ) :
    T.project e (T.onEdge g t) = 0 := by
  have hne : g ≠ e := by
    rintro rfl
    have hh := hg.2
    rw [T.finish] at hh
    contradiction
  unfold project onEdge
  rw [T.other e g hne]
  split
  · rw [pdist_sym _ (T.v g) (T.v e),T.across e,hg.2,pdist_sym _ (T.u e)]
    simp
  · rw [pdist_sym _ (T.u g) (T.v e),T.across e,hg.1,pdist_sym _ (T.u e)]
    simp

variable [Fintype J]

/-- The unclipped score is nonpositive, forcing the edge score to
be paid by the competing side. -/
theorem near_charge (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hx : T.point o leaf x p) (hpos : 0 < T.cost e)
    (hg : T.inSide e false g) (he : p (T.u g) + p (T.v g) = T.cost g)
    (hfar : T.suppressed e true x)
    (hnear : ∀ f, T.inSide e false f → T.directed x (T.u e) f ≤ M) :
    x e ≤ k*M := by
  obtain ⟨w,hw⟩ := T.raw_exists hl x e
  have hproj := T.project_raw ho hx hw
  obtain ⟨_,_,_,hp⟩ := hx
  rw [T.on_edge_of_sum hp.vector he,T.near_projection hg] at hproj
  have hn : w ≤ 0 := by
    have hh := (le_max_right (0:ℝ) (min (T.cost e) w)).trans_eq hproj.symm
    exact (min_le_iff.mp hh).resolve_left (not_le_of_gt hpos)
  obtain ⟨X,Y,hX,hY,rfl⟩ := hw
  rw [T.side_zero hfar hY] at hn
  linarith [T.side_upper hk hM (e := e) (b := false) hnear hX]

/-- The separating-edge implication used for a forbidden point in
(12). The inactive branch needs only B = 0. The comparison along the
prefix is the last witness inequality, not a perturbation comparison. -/
theorem forbidden_distance (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) (hk' : 1 ≤ k) (hL : 0 ≤ L)
    (hT : 0 ≤ T₀) (hδ : 0 ≤ δ) (hΔ : 0 ≤ Δ) (hA : 0 < A) (ha : 2*(2*k+1)*L ≤ A)
    (hx : T.point o leaf x p) (hpos : 0 < T.cost e)
    (hg : T.inSide e false g) (he : p (T.u g) + p (T.v g) = T.cost g)
    (hnear : ∀ f, T.inSide e false f → T.directed x (T.u e) f ≤ 2*A*k*T₀*δ + L*Δ)
    (hactive : B = 0 ∨ T.suppressed e true x ∧ A*B ≤ x e + L*Δ)
    (hw : Δ ≤ max (2*k*T₀*δ) B) :
    Δ ≤ 100*k^2*(1+T₀)*δ := by
  apply absorb_forbidden hk' hL hT hδ hΔ hA ha hw
  have hk₀ : 0 ≤ k := by linarith
  rcases hactive with rfl|⟨hf,hs⟩
  · rw [mul_zero]
    positivity
  have hh := T.near_charge ho hl hk (M := 2*A*k*T₀*δ + L*Δ) (by positivity)
    hx hpos hg he hf hnear
  linarith

end SplitTree
end KiwiLean.R412
