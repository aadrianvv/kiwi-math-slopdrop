import KiwiLean.R403BoundedInvariantProduct

/-! Conditional compression of an alpha-invariant multiplier to one
beta-character: on that character its matrix coefficients depend only on
the coefficient projected to the common invariants. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (t : I → E) (s : J → E)

local notation "H" => Lp ℂ 2 μ
local notation "conj" => starRingEnd ℂ

theorem same_character_product_mem_invariants {f g m : H} {z : E}
    (hf : f ∈ normalSpace a s z) (hg : g ∈ normalSpace a s z)
    (hm : ∀ᵐ ω ∂μ, m ω = f ω * conj (g ω)) :
    m ∈ normalSpace a s 0 := by
  apply (normalSpace_iff a s 0 m).mpr
  intro i
  filter_upwards [hm, (a.preserving (s i)).quasiMeasurePreserving.ae_eq_comp hm,
    (normalSpace_iff a s z f).mp hf i, (normalSpace_iff a s z g).mp hg i]
    with ω h₁ h₂ h₃ h₄
  change m (a.τ (s i) ω) = f (a.τ (s i) ω) * conj (g (a.τ (s i) ω)) at h₂
  rw [h₂,h₃,h₄,h₁,map_mul]
  have hw : normalWeight s z i * conj (normalWeight s z i) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, normalWeight_norm, one_pow, Complex.ofReal_one]
  rw [show (normalWeight s z i * f ω) *
      (conj (normalWeight s z i) * conj (g ω)) =
        (normalWeight s z i * conj (normalWeight s z i)) * (f ω * conj (g ω)) by ring,
      hw, one_mul]
  simp [normalWeight]

theorem invariant_multiplier_compression {f g m b u v : H} {z : E}
    (hf : f ∈ normalSpace a s z) (hg : g ∈ normalSpace a s z)
    (hb : b ∈ normalSpace a t 0)
    (hm : ∀ᵐ ω ∂μ, m ω = f ω * conj (g ω))
    (hu : ∀ᵐ ω ∂μ, u ω = b ω * g ω)
    (hv : ∀ᵐ ω ∂μ, v ω = ((normalSpace a (Sum.elim t s) 0).starProjection b : H) ω * g ω) :
    ⟪f,u⟫ = ⟪f,v⟫ := by
  let V := normalSpace a (Sum.elim t s) 0
  have hmb := same_character_product_mem_invariants a s hf hg hm
  have eq := pairing_invariants a t s b m hb hmb
  have orth := V.starProjection_inner_eq_zero m (V.starProjection b)
    (Submodule.starProjection_apply_mem _ _)
  rw [inner_sub_left, sub_eq_zero] at orth
  have hem : ⟪m,b⟫ = ⟪m,V.starProjection b⟫ := by
    calc
      _ = conj ⟪b,m⟫ := (inner_conj_symm _ _).symm
      _ = conj ⟪V.starProjection b,V.starProjection m⟫ := by rw [eq]
      _ = ⟪V.starProjection m,V.starProjection b⟫ := inner_conj_symm _ _
      _ = _ := orth.symm
  have h₁ : ⟪f,u⟫ = ⟪m,b⟫ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu, hm] with ω hu hm
    simp only [RCLike.inner_apply,hu,hm,map_mul,RCLike.conj_conj]
    ring
  have h₂ : ⟪f,v⟫ = ⟪m,V.starProjection b⟫ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv, hm] with ω hv hm
    simp only [RCLike.inner_apply,hv,hm,map_mul,RCLike.conj_conj]
    ring
  exact h₁.trans (hem.trans h₂.symm)

theorem bounded_invariant_multiplier_compression [IsFiniteMeasure μ]
    {f g b u v : H} {z : E} {A B : ℝ} (hA : 0 ≤ A)
    (fb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ A) (gb : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ B)
    (hf : f ∈ normalSpace a s z) (hg : g ∈ normalSpace a s z)
    (hb : b ∈ normalSpace a t 0)
    (hu : ∀ᵐ ω ∂μ, u ω = b ω * g ω)
    (hv : ∀ᵐ ω ∂μ, v ω = ((normalSpace a (Sum.elim t s) 0).starProjection b : H) ω * g ω) :
    ⟪f,u⟫ = ⟪f,v⟫ := by
  have hc : Continuous (conj : ℂ → ℂ) := Complex.continuous_conj
  have hm : MemLp (fun ω ↦ f ω * conj (g ω)) 2 μ := by
    refine MemLp.of_bound ((Lp.aestronglyMeasurable f).mul
      (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))) (A * B) ?_
    filter_upwards [fb,gb] with ω hb₁ hb₂
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul hb₁ hb₂ (norm_nonneg _) hA
  exact invariant_multiplier_compression a t s hf hg hb hm.coeFn_toLp hu hv

#print axioms bounded_invariant_multiplier_compression

end KiwiLean.R403.Transfer.Action
