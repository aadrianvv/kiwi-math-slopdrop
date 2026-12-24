import KiwiLean.S0005.Variation

/-! S0005. Integrability on time × probability space and the pathwise
variation formula for an arbitrary product of occupations. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Observations Filter
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ → Ω → ℂ}

abbrev clockMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

namespace Terms

variable {n : ℕ} {f : Observations Ω → Ω → ℂ}

theorem mem (v : Terms n f) (h : Brownian μ W) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    MemLp (f (atTime W s)) 2 μ := by
  induction v with
  | zero => exact memLp_const _
  | raw a I => exact h.raw_mem a I hs
  | add _ _ u v => exact u.add v

theorem mem_prod (v : Terms n f) (h : Brownian μ W) :
    MemLp (fun p : ℝ × Ω => f (atTime W p.1) p.2) 2 (clockMeasure.prod μ) := by
  induction v with
  | zero => exact memLp_const _
  | raw a I =>
    exact (memLp_two_iff_integrable_sq_norm (h.raw_meas a I).aestronglyMeasurable).mpr
      ((h.rawBounds a I).on_unit (h.raw_meas a I) 2)
  | add _ _ u v => exact u.add v

theorem path_int (v : Terms n f) (h : Brownian μ W) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s => f (atTime W s) ω) (Icc (0:ℝ) 1) :=
  ((v.mem_prod h).integrable (by norm_num)).prod_left_ae

end Terms

namespace Brownian
variable (h : Brownian μ W)
include h

theorem occupation_prod (I : List Mode) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0:ℝ) 1,
      Jet.prod (atTime W t) I ω =
       (if I = [] then 1 else 0) + ∫ s in Icc (0:ℝ) t, variation (atTime W s) I ω := by
  classical
  induction I with
  | nil => simp [Jet.prod,variation]
  | cons i I ih =>
    filter_upwards [ih,(Terms.variation_terms (Ω := Ω) (i::I)).path_int h,(Terms.variation_terms I).path_int h,
      (Terms.raw (Ω := Ω) i []).path_int h] with ω b v j k
    simp only [raw,List.map_nil,List.prod_nil,mul_one] at k
    intro t ht
    have d := Icc_subset_Icc (a₁ := (0:ℝ)) le_rfl ht.2
    have k' := k.mono_set d
    have j' := j.mono_set d
    have u (s : ℝ) :
        (atTime W s).U i ω = ∫ r in Icc (0:ℝ) s, (atTime W r).A i ω := rfl
    rw [show Jet.prod (atTime W t) (i::I) ω =
      (atTime W t).U i ω * Jet.prod (atTime W t) I ω by simp [Jet.prod],b t ht,u,
      mul_add,time_product k' j',←integral_mul_const]
    have w : IntegrableOn (fun s => (atTime W s).A i ω *
        (if I = [] then (1:ℂ) else 0)) (Icc (0:ℝ) t) := k'.mul_const _
    have e (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
        (atTime W s).A i ω * (if I = [] then 1 else 0) +
        ((atTime W s).A i ω * (∫ r in Icc (0:ℝ) s, variation (atTime W r) I ω) +
        (∫ r in Icc (0:ℝ) s, (atTime W r).A i ω) * variation (atTime W s) I ω) =
        variation (atTime W s) (i::I) ω := by
      rw [variation,b s (d hs),u,mul_add,add_assoc]
    simp only [List.cons_ne_nil,ite_false,zero_add]
    have eq := integral_congr_ae (μ := volume.restrict (Icc (0:ℝ) t))
      ((ae_restrict_mem measurableSet_Icc).mono e)
    rw [←eq,integral_add w]
    apply Integrable.congr (f := fun s =>
      variation (atTime W s) (i::I) ω - (atTime W s).A i ω * (if I = [] then 1 else 0))
    · exact (v.mono_set d).sub w
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    rw [←e s hs,add_sub_cancel_left]

end Brownian
#print axioms Brownian.occupation_prod
end KiwiLean.S0005
