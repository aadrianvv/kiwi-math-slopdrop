import KiwiLean.S0005.VariationPath
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! S0005. Integrating a homogeneous correlation against a time
derivative replaces integration by division by the scaling degree. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Observations Filter
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ → Ω → ℂ}

structure ScaledTest (μ : Measure Ω) (W : ℝ → Ω → ℂ) (d : ℕ) (X : Ω → ℂ) : Prop where
  mem : MemLp X 2 μ
  mean : (d:ℂ) * ∫ ω, X ω ∂μ = 0
  raw : ∀ (a : Mode) (I : List Mode) {t : ℝ}, t ∈ Ioc (0:ℝ) 1 →
    (∫ ω, X ω * (atTime W t).raw a I ω ∂μ) =
      (t:ℂ)^(d + a.deg I) * ∫ ω, X ω * (path W).raw a I ω ∂μ

namespace ScaledTest

private theorem scale_power {m : ℕ} (hm : 0 < m) :
    (m:ℂ) * (∫ t in Ioc (0:ℝ) 1, (t:ℂ) ^ (m-1)) = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one,←Complex.ofReal_pow,integral_complex_ofReal]
  rw [←intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast,Nat.cast_succ]
  have z : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

variable {d n : ℕ} {X : Ω → ℂ} (v : ScaledTest μ W d X) (h : Brownian μ W)
include v h

theorem terms {f : Observations Ω → Ω → ℂ} (p : Terms n f)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ ω, X ω * f (atTime W t) ω ∂μ) =
      (t:ℂ)^(d+n-1) * ∫ ω, X ω * f (path W) ω ∂μ := by
  induction p with
  | zero => simp
  | raw a I =>
    rw [show d + (a.deg I + 1) - 1 = d + a.deg I by omega]
    exact v.raw a I ht
  | @add n f g f' g' u w =>
    have u1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    have m {j : Observations Ω → Ω → ℂ} (b : Terms n j) {s : ℝ} (l : s ∈ Icc (0:ℝ) 1) :
        Integrable (fun ω => X ω * j (atTime W s) ω) μ :=
      v.mem.integrable_mul (b.mem h l)
    simp only [mul_add]
    rw [integral_add (m f' (Ioc_subset_Icc_self ht))
      (m g' (Ioc_subset_Icc_self ht)),u,w]
    change _ = _ * (∫ ω, X ω * f (atTime W 1) ω + X ω * g (atTime W 1) ω ∂μ)
    rw [integral_add (m f' u1)
      (m g' u1),mul_add]
    rfl

theorem relation (I : List Mode) :
    ((d + weight I : ℕ):ℂ) * (∫ ω, X ω * Jet.prod (path W) I ω ∂μ) =
      ∫ ω, X ω * variation (path W) I ω ∂μ := by
  cases I with
  | nil => simpa [Jet.prod,weight,variation] using v.mean
  | cons i J =>
    let I := i::J
    have vi := Terms.variation_terms (Ω := Ω) I
    have : IsProbabilityMeasure clockMeasure := ⟨by simp [clockMeasure,Real.volume_Icc]⟩
    have y : MemLp (fun p : ℝ × Ω => X p.2) 2 (clockMeasure.prod μ) :=
      v.mem.comp_measurePreserving measurePreserving_snd
    have ii : Integrable (fun p : ℝ × Ω => X p.2 * variation (atTime W p.1) I p.2)
        (clockMeasure.prod μ) := y.integrable_mul (vi.mem_prod h)
    have e : (∫ ω, X ω * Jet.prod (path W) I ω ∂μ) =
        ∫ t in Ioc (0:ℝ) 1, ∫ ω, X ω * variation (atTime W t) I ω ∂μ := by
      rw [←integral_Icc_eq_integral_Ioc,←integral_prod _ ii,integral_prod_symm _ ii]
      apply integral_congr_ae
      filter_upwards [h.occupation_prod I] with ω eq
      have b := eq 1 ⟨zero_le_one,le_rfl⟩
      simp only [I,List.cons_ne_nil,ite_false,zero_add] at b
      change X ω * Jet.prod (atTime W 1) I ω = _
      rw [b,integral_const_mul]
    have q := integral_congr_ae (μ := volume.restrict (Ioc (0:ℝ) 1))
      ((ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => v.terms h vi ht))
    rw [e,q,integral_mul_const,←mul_assoc,scale_power (by simp [weight]),one_mul]

end ScaledTest

#print axioms ScaledTest.relation
end KiwiLean.S0005
