import KiwiLean.S0012.SpineCutoffNorm
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.FieldSimp

/-! A true bounded-weight cutoff of arbitrarily large Q-mass, with its
normalized indicator of exact Q-mean 1 and exact real L² norm. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem large_weight_cutoff (Q : Measure Ω) [IsProbabilityMeasure Q]
    (w : Ω→ℝ) (q : ℝ≥0∞) (hq : q<1) :
    ∃ R : ℕ, q<Q {T|w T≤(R:ℝ)} := by
  let H (R : ℕ) : Set Ω := {T|w T≤(R:ℝ)}
  have hm : Monotone H := by
    intro n k hn T hT
    change w T≤(n:ℝ) at hT
    change w T≤(k:ℝ)
    exact hT.trans (by exact_mod_cast hn)
  have hU : (⋃ R : ℕ,H R)=Set.univ := by
    ext T
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨R,hR⟩:=exists_nat_ge (w T)
      exact mem_iUnion.mpr ⟨R,hR⟩
  have E : (⨆ R : ℕ,Q (H R))=1 := by rw [←hm.measure_iUnion,hU,measure_univ]
  by_contra! h
  have B : (⨆ R : ℕ,Q (H R))≤q := iSup_le h
  rw [E] at B
  exact hq.not_ge B

theorem normalized_indicator (Q : Measure Ω) [IsProbabilityMeasure Q]
    (H : Set Ω) (hH : MeasurableSet H) (hpos : 0<Q H) :
    let h := (Q.real H)⁻¹ • H.indicator (fun _=>(1:ℝ))
    Measurable h ∧ MemLp h 2 Q ∧ (∫ T,h T ∂Q)=1 ∧ lpNorm h 2 Q=(Real.sqrt (Q.real H))⁻¹ := by
  dsimp only
  let i := H.indicator (fun _=>(1:ℝ))
  let p:=Q.real H
  have hp : 0<p := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  let h:=p⁻¹ • i
  have hi : Measurable i := measurable_const.indicator hH
  obtain ⟨hI,hN⟩:=real_L2_indicator_norm Q H hH
  have hLp : MemLp h 2 Q := hI.const_smul _
  refine ⟨hi.const_smul _,hLp,?_,?_⟩
  · have E : (∫ T,i T ∂Q)=p := by
      unfold i p
      rw [integral_indicator hH,integral_const]
      simp
    rw [show (∫ T,h T ∂Q)=p⁻¹*∫ T,i T ∂Q by change (∫ T,p⁻¹ • i T ∂Q)=_; rw [integral_smul]; rfl,E,inv_mul_cancel₀ hp.ne']
  · change lpNorm (p⁻¹ • i) 2 Q=(Real.sqrt p)⁻¹
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),hN]
    have hs : 0<Real.sqrt p := Real.sqrt_pos.mpr hp
    change p⁻¹*Real.sqrt p=(Real.sqrt p)⁻¹
    field_simp [hp.ne',hs.ne']
    exact Real.sq_sqrt hp.le

#print axioms large_weight_cutoff
#print axioms normalized_indicator
end
end KiwiLean.S0012
