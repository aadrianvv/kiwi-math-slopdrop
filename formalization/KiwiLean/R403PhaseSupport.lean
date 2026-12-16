import KiwiLean.R403NormalPhase
import KiwiLean.R403BandSpace
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! R403 §4: a common eigenphase carries the whole eigenspace,
not just a chosen countable family. A bounded multiplier vanishes
on the dense family and hence on every vector in the subspace. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal lp ComplexConjugate Classical

namespace KiwiLean.R403.NormalPhase

variable {X I : Type*}

private theorem phase_support_bound (f : ℕ → X → ℂ) (x : X) :
    ‖chosenPhase f x‖ ≤ 1 := by rw [chosenPhase_norm]; split <;> norm_num

private theorem phase_support_self (f : ℕ → X → ℂ) (x : X) (n : ℕ) :
    ((chosenPhase f x)*conj (chosenPhase f x))*f n x = f n x := by
  by_cases h : ∀ i, f i x = 0
  · rw [h n,mul_zero]
  · have hn : ‖chosenPhase f x‖ = 1 := by simp [chosenPhase_norm,h]
    have hm : chosenPhase f x * conj (chosenPhase f x) = 1 := by
      simp only [Complex.mul_conj', hn, Complex.ofReal_one, one_pow]
    simp [hm]

variable [MeasurableSpace X] {μ : Measure X}

theorem exists_phase_support (S : Submodule ℂ (Lp ℂ 2 μ)) [SeparableSpace S]
    (τ : I → X → X) (χ : I → ℂ)
    (mp : ∀ i, QuasiMeasurePreserving (τ i) μ μ) (hc : ∀ i, ‖χ i‖ = 1)
    (eig : ∀ (g : S) i, ∀ᵐ x ∂μ, (g : Lp ℂ 2 μ) (τ i x) = χ i * (g : Lp ℂ 2 μ) x) :
    ∃ u : X → ℂ, Measurable u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
      (∀ i, ∀ᵐ x ∂μ, u (τ i x) = χ i * u x) ∧
      ∀ (g : S), ∀ᵐ x ∂μ, (u x * conj (u x)) * (g : Lp ℂ 2 μ) x = (g : Lp ℂ 2 μ) x := by
  let d : ℕ → S := denseSeq S
  let ls (n : ℕ) := Lp.aestronglyMeasurable (d n : Lp ℂ 2 μ)
  let f (n : ℕ) := (ls n).mk (d n : Lp ℂ 2 μ)
  have fmeas (n : ℕ) : Measurable (f n) := (ls n).stronglyMeasurable_mk.measurable
  have eq (n : ℕ) : (d n : Lp ℂ 2 μ) =ᵐ[μ] f n := (ls n).ae_eq_mk
  have acts (i : I) (n : ℕ) : ∀ᵐ x ∂μ, f n (τ i x) = χ i * f n x := by
    filter_upwards [(mp i).ae_eq_comp (eq n),eq n,eig (d n) i] with x h₁ h₂ h₃
    change (d n : Lp ℂ 2 μ) (τ i x) = f n (τ i x) at h₁
    rw [← h₁, ← h₂, h₃]
  let u := chosenPhase f
  have um : Measurable u := measurable_chosenPhase fmeas
  have ub (x : X) : ‖u x‖ ≤ 1 := phase_support_bound f x
  refine ⟨u,um,ub,chosenPhase_ae_covariance μ τ χ hc f acts,?_⟩
  let m (x : X) := u x * conj (u x) - 1
  have mm : Measurable m := (um.mul (Complex.continuous_conj.measurable.comp um)).sub_const 1
  have bound (x : X) : ‖m x‖ ≤ 2 := by
    calc
      _ ≤ ‖u x * conj (u x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_conj, norm_one]
        have hh := mul_le_mul (ub x) (ub x) (norm_nonneg _) zero_le_one
        linarith
  obtain ⟨L,hL⟩ := Band.multiplier (μ := μ) mm (Eventually.of_forall bound)
  let L' := L.comp S.subtypeL
  have zero (n : ℕ) : L' (d n) = 0 := by
    apply Lp.ext
    filter_upwards [hL (d n : Lp ℂ 2 μ),eq n,Lp.coeFn_zero ℂ 2 μ] with x hl he hz
    change (L (d n : Lp ℂ 2 μ)) x = (0 : Lp ℂ 2 μ) x
    rw [hl,he,hz]
    change (u x * conj (u x) - 1)*f n x = 0
    rw [sub_mul,one_mul,phase_support_self,sub_self]
  intro g
  have all : L' g = 0 := (denseRange_denseSeq S).induction_on g
    (isClosed_eq L'.continuous continuous_const) zero
  have all' : L (g : Lp ℂ 2 μ) = 0 := all
  filter_upwards [hL (g : Lp ℂ 2 μ),Lp.coeFn_zero ℂ 2 μ] with x he hz
  rw [all',hz] at he
  change 0 = (u x * conj (u x) - 1) * (g : Lp ℂ 2 μ) x at he
  rw [sub_mul,one_mul] at he
  exact sub_eq_zero.mp he.symm

#print axioms exists_phase_support

end KiwiLean.R403.NormalPhase
