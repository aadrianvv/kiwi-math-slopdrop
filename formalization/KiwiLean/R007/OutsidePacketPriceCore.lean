import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Controls all exterior tests even after completely dropping an arbitrary
unit of monitoring. Relative to the full survival mass, a packet-sized bump
only costs polynomially in its height. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Real
open scoped ENNReal

theorem outside_packet_from_prices {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {X:ℝ→ℝ→Ω→ℝ}
    (drop:∀{T:ℝ} {ι:Type} [Countable ι] (t k:ι→ℝ) (mark:ι→Prop) {p:ℝ},0<p→
      p≤P.real {w|∀i:{i//mark i},X T (t i) w≤k i}→
      P.real {w|∀i:{i//¬mark i},X T (t i) w≤k i}≤p⁻¹*P.real {w|∀i,X T (t i) w≤k i})
    (unitPrice:∃ p : ℝ, 0<p ∧ p≤1 ∧ ∀ {s T : ℝ}, 0≤s → s+1≤T →
    ∀ {ι : Type} [Countable ι] (x : ι → ℝ), (∀ i, x i∈Icc 0 1) →
    p ≤ P.real {w | ∀ i, X T (s+x i) w ≤ -1})
    (bump:∃ B α : ℝ, 0<B ∧ 0≤α ∧ ∀ {T D s : ℝ}, 1≤T → 0≤D → s∈Icc 0 T →
    ∀ {ι : Type} [Countable ι] (t k : ι → ℝ), (∀ i, t i∈Icc 0 T) → (∀ i, 0≤k i) →
    P.real {w | ∀ i, X T (t i) w ≤ k i + D*exp (-(1/2)*|t i-s|)} ≤
      B*(1+D)^α*P.real {w | ∀ i, X T (t i) w ≤ k i}) :
    ∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T s D:ℝ},1≤T → 0≤s → s+1≤T → 0≤D →
    ∀{ι:Type} [Countable ι] (t k:ι→ℝ), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    P.real {w|∀i:{i//t i∉Icc s (s+1)},X T (t i) w≤k i+D*exp (-(1/2)*|t i-s|)} ≤
      B*(1+D)^α*P.real {w|∀i,X T (t i) w≤k i} := by
  obtain ⟨p,hp,p1,H⟩:=unitPrice
  obtain ⟨B,α,bp,ap,G⟩:=bump
  refine ⟨p⁻¹*B,α,mul_pos (inv_pos.mpr hp) bp,ap,?_⟩
  intro T s D hT hs hs' hD ι inst t k ht hk
  let f:=fun i=>k i+D*exp (-(1/2)*|t i-s|)
  let mark:=fun i=>t i∈Icc s (s+1)
  have ih(i:{i//mark i}):t i-s∈Icc 0 1:=⟨sub_nonneg.mpr i.property.1,by linarith [i.property.2]⟩
  have Punit:=H hs hs' (fun i:{i//mark i}=>t i-s) ih
  simp only [show ∀ x:ℝ,s+(x-s)=x by intro x;ring] at Punit
  have strong:p≤P.real {w|∀i:{i//mark i},X T (t i) w≤f i}:= by
    refine Punit.trans (measureReal_mono ?_ (measure_ne_top P _))
    exact fun w h i=>(h i).trans ((by norm_num : (-1:ℝ)≤0).trans (add_nonneg (hk i) (mul_nonneg hD (exp_pos _).le)))
  have rem:=drop t f mark hp strong
  have up:=G hT hD ⟨hs,by linarith⟩ t k ht hk
  exact rem.trans ((mul_le_mul_of_nonneg_left up (inv_nonneg.mpr hp.le)).trans_eq (by ring))
#print axioms outside_packet_from_prices
end KiwiLean.R007.Gaussian
