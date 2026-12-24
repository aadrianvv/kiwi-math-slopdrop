import KiwiLean.S0006.SaturatedBody

/-! Convexity on subspaces satisfying the explicit axial bound. -/
namespace KiwiLean.S0006
open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem satBody_section_convex (α β : ℝ) (ha : 0≤α) (hb : 0≤β) (m : ℕ) (hm : 0<m)
    (hbudget : 2*β+α/(m:ℝ)≤1) (e : E) (he : ‖e‖=1) (S : Submodule ℝ E)
    (hS : ∀ x∈S, α*(axial e x)^2≤β*‖x‖^2) :
    Convex ℝ (satBody α m e ∩ (S:Set E)) := by
  let ell : S →ₗ[ℝ] ℝ := (axial e).comp S.subtype
  have hnorm : ∀ x:S, (ell x)^2≤‖x‖^2 := fun x => axial_norm_bound e he x
  have hweighted : ∀ x:S, α*(ell x)^2≤β*‖x‖^2 := fun x => hS x x.property
  have hc := satGauge_convex_unit α β ha hb m hm hbudget ell hnorm hweighted
  have hset : satBody α m e ∩ (S:Set E) = S.subtype '' {x : S | satGauge α m ell x≤1} := by
    ext x; constructor
    · rintro ⟨hx,hS⟩
      exact ⟨⟨x,hS⟩,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
  rw [hset]
  exact hc.linear_image S.subtype

/-- If the axis fails the squared-distance near-span test, every vector
in the tested subspace obeys the weighted axial estimate. -/
lemma satBody_good_projection (δ : ℝ) (hδ : 0<δ) (_hδ' : δ≤1) (α : ℝ) (ha : 0≤α)
    (e : E) (he : ‖e‖=1) (S : Submodule ℝ E)
    (hfar : ∀ w∈S, δ≤‖e-w‖) :
    ∀ x∈S, α*(axial e x)^2≤α*(1-δ^2)*‖x‖^2 := by
  intro x hx
  by_cases hx0 : x=0
  · simp [hx0]
  have hn := norm_pos_iff.mpr hx0
  let a := axial e x/‖x‖^2
  have hdist := hfar (a • x) (S.smul_mem a hx)
  have hsq := pow_le_pow_left₀ hδ.le hdist 2
  have hnorm : ‖e-a • x‖^2=1-(axial e x)^2/‖x‖^2 := by
    rw [norm_sub_sq_real]
    simp only [norm_smul,Real.norm_eq_abs,he,one_pow,mul_pow,sq_abs,real_inner_smul_right]
    change 1-2*(a*axial e x)+a^2*‖x‖^2=_
    dsimp [a]
    field_simp [hn.ne']
    ring
  rw [hnorm] at hsq
  have hh : (axial e x)^2/‖x‖^2≤1-δ^2 := by linarith
  have hh' := (div_le_iff₀ (sq_pos_of_pos hn)).mp hh
  nlinarith [mul_le_mul_of_nonneg_left hh' ha]

end KiwiLean.S0006
