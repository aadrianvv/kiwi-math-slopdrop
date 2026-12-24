import KiwiLean.R403RidgeChart

/-! # Unit lines for the two spectral characters

We scale each nonzero wall form by its Riesz representative's norm,
so the parameter on its normal line is isometric and its character
parameter is precisely the adjoint coordinate.
-/

set_option autoImplicit false

open Set Module
noncomputable section
namespace KiwiLean.R403.RidgeChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def dual (h : E →L[ℝ] ℝ) : E := (InnerProductSpace.toDual ℝ E).symm h

def axis (h : E →L[ℝ] ℝ) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (‖dual h‖⁻¹ • dual h)

theorem dual_inner (h : E →L[ℝ] ℝ) (x : E) : inner ℝ (dual h) x = h x :=
  InnerProductSpace.toDual_symm_apply

theorem dual_ne {h : E →L[ℝ] ℝ} (hh : h ≠ 0) : dual h ≠ 0 := by
  intro he
  apply hh
  ext x
  rw [← dual_inner,he,inner_zero_left]
  rfl

theorem axis_norm {h : E →L[ℝ] ℝ} (hh : h ≠ 0) (t : ℝ) : ‖axis h t‖ = ‖t‖ := by
  change ‖t • (‖dual h‖⁻¹ • dual h)‖ = ‖t‖
  rw [norm_smul,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (dual_ne hh)),
    mul_one]

theorem axis_inner {h : E →L[ℝ] ℝ} (hh : h ≠ 0) (s t : ℝ) :
    inner ℝ (axis h s) (axis h t) = inner ℝ s t := by
  let i : ℝ →ₗᵢ[ℝ] E := ⟨(axis h).toLinearMap, axis_norm hh⟩
  exact i.inner_map_map s t

theorem axis_pairing (h : E →L[ℝ] ℝ) (t : ℝ) (x : E) :
    inner ℝ (axis h t) x = t * (h x / ‖dual h‖) := by
  change inner ℝ (t • (‖dual h‖⁻¹ • dual h)) x = _
  rw [real_inner_smul_left, real_inner_smul_left, dual_inner,div_eq_inv_mul]

theorem axis_adjoint (h : E →L[ℝ] ℝ) (x : E) :
    (axis h).adjoint x = h x / ‖dual h‖ := by
  have he := ContinuousLinearMap.adjoint_inner_right (axis h) (1 : ℝ) x
  rw [axis_pairing,one_mul] at he
  simpa only [RCLike.inner_apply, map_one, mul_one] using he

theorem axis_iff {h : E →L[ℝ] ℝ} (hh : h ≠ 0) (b : ℝ) (x : E) :
    (axis h).adjoint x = b / ‖dual h‖ ↔ h x = b := by
  rw [axis_adjoint, div_left_inj' (norm_ne_zero_iff.mpr (dual_ne hh))]

variable {f : E →L[ℝ] ℝ} {l : f.ker →L[ℝ] ℝ}

theorem axis_range {h : E →L[ℝ] ℝ} (hz : ∀ s, h (J f l s) = 0) (t : ℝ) :
    axis h t ∈ range (N f l) := by
  have he : (L f l) (axis h t) = 0 := by
    apply ext_inner_right ℝ
    intro s
    rw [ContinuousLinearMap.adjoint_inner_left, axis_pairing,hz,zero_div,mul_zero,inner_zero_left]
  exact ⟨⟨axis h t,he⟩,rfl⟩

theorem lines_span (hf : f ≠ 0) (hl : l ≠ 0)
    {α β : ℝ →L[ℝ] E} (ha : ∀ t, α t ∈ range (N f l)) (hb : ∀ t, β t ∈ range (N f l))
    (ha' : α 1 ≠ 0) (hβ : ∀ r : ℝ, r • α 1 ≠ β 1) (g : G f l) :
    ∃ s t : ℝ, N f l g = α s + β t := by
  let v : Fin 2 → E := ![β 1,α 1]
  have hlin : LinearIndependent ℝ v := linearIndependent_fin2.mpr ⟨ha',hβ⟩
  have he : range v = {β 1, α 1} := by
    ext x
    rw [mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have hs : Submodule.span ℝ (range v) ≤ G f l := by
    rw [he,Submodule.span_le]
    rintro x (rfl|hx)
    · obtain ⟨y,hy⟩ := hb 1
      exact hy ▸ y.property
    · rw [mem_singleton_iff] at hx
      obtain ⟨y,hy⟩ := ha 1
      subst x
      exact hy ▸ y.property
  have heq : Submodule.span ℝ (range v) = G f l :=
    Submodule.eq_of_le_of_finrank_le hs (by
      rw [rank_normal f l hf hl, finrank_span_eq_card hlin,Fintype.card_fin])
  have hg : N f l g ∈ Submodule.span ℝ (range v) := heq.symm ▸ g.property
  rw [he,Submodule.mem_span_pair] at hg
  obtain ⟨t,s,h⟩ := hg
  refine ⟨s,t,?_⟩
  rw [← h,← map_smul,← map_smul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,add_comm]

end KiwiLean.R403.RidgeChart
