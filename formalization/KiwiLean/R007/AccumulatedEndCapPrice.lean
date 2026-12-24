import KiwiLean.R007.EndCapDeletion
import KiwiLean.R007.SoftWindowBound
/-! Multiplicative exterior test price after deleting any fixed pair of
end caps and adding an arbitrary exponentially tapered increment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem outside_endcap_price {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (n:ℕ) {η:ℝ} (pos:0<η) :
    ∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T D:ℝ},1≤T → 0≤D → ∀{ι:Type} [Countable ι] (t k:ι→ℝ),
    (∀ i,t i∈Icc 0 T) → (∀ i,0≤k i) →
    P.real {w|∀ i:{i//¬⌊endDepth T (t i)⌋₊<n},J (interior T (t i)) w≤
      k i+D*exp (-η*endDepth T (t i))} ≤ B*(1+D)^α*P.real {w|∀ i,J (interior T (t i)) w≤k i} := by
  obtain ⟨p,hp,p1,E⟩:=finite_end_cap_deletion law
  obtain ⟨B,α,bp,ap,G⟩:=finite_soft_polynomial law pos
  refine ⟨(p^n)⁻¹*B,α,mul_pos (inv_pos.mpr (pow_pos hp _)) bp,ap,?_⟩
  intro T D hT hD ι _ t k ht hk
  let f:=fun i=>k i+D*exp (-η*endDepth T (t i))
  have ek(i):0≤f i:=add_nonneg (hk i) (mul_nonneg hD (exp_pos _).le)
  exact (E hT t f ht ek n).trans ((mul_le_mul_of_nonneg_left (G hT hD t k ht hk)
    (inv_nonneg.mpr (pow_nonneg hp.le _))).trans_eq (by ring))
#print axioms outside_endcap_price
end KiwiLean.R007.Gaussian
