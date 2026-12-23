import KiwiLean.S0012.Branching
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Literal one-step reversed spine identity. Tilting the root law by W and
choosing a child with the limit-uniform ratio cancels the parent W. The
actual iid child forest law then gives the size-biased root and child
weight appearing in the reverse autoregressive spine. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- The actual weight-biased law on tree tables. -/
def spineLaw (w : Tree→ℝ≥0∞) : Measure Tree := (gw ν).withDensity w

theorem spineLaw_probability (w : Tree→ℝ≥0∞) (_hw : Measurable w) (hmean : ∫⁻ T,w T ∂gw ν=1) :
    IsProbabilityMeasure (spineLaw ν w) := by
  constructor
  simp [spineLaw,withDensity_apply _ MeasurableSet.univ,hmean]

/-- The stationary law and the original GW law have exactly the same null
sets whenever the actual martingale weight is positive almost surely. -/
theorem spineLaw_ae_iff (w : Tree→ℝ≥0∞) (hw : Measurable w)
    (hwp : ∀ᵐ T ∂gw ν,w T≠0) (p : Tree→Prop) :
    (∀ᵐ T ∂spineLaw ν w,p T) ↔ ∀ᵐ T ∂gw ν,p T := by
  rw [spineLaw,ae_withDensity_iff hw]
  constructor
  · intro h
    filter_upwards [h,hwp] with T ht hw'
    exact ht hw'
  · intro h
    filter_upwards [h] with T ht _
    exact ht

/-- The exact one-step integral, for arbitrary measurable tests of the
root degree, chosen index, and the whole actual child forest. -/
theorem uniform_spine_step (w : Tree→ℝ≥0∞) (hw : Measurable w)
    (hwp : ∀ᵐ T ∂gw ν,w T≠0 ∧ w T≠∞)
    (m : ℝ≥0∞) (hm : m≠0) (hmf : m≠∞)
    (f : ℕ→ℕ→(ℕ→Tree)→ℝ≥0∞) (hf : ∀ k i,Measurable (f k i)) :
    ∫⁻ T, ∑ i∈Finset.range (T []), (w (forest [] T i)/(m*w T))*f (T []) i (forest [] T) ∂spineLaw ν w =
      ∑' k : ℕ, ν {k} * ∫⁻ X, ∑ i∈Finset.range k, (w (X i)/m)*f k i X ∂Measure.infinitePi (fun _ : ℕ=>gw ν) := by
  let F (k : ℕ) (X : ℕ→Tree) := ∑ i∈Finset.range k,(w (X i)/m)*f k i X
  have hF (k : ℕ) : Measurable (F k) := Finset.measurable_sum _ fun i _=>((hw.comp (measurable_pi_apply i)).div measurable_const).mul (hf k i)
  let G (T : Tree) := ∑ i∈Finset.range (T []), (w (forest [] T i)/(m*w T))*f (T []) i (forest [] T)
  have hG : Measurable G := by
    have E (T : Tree) : G T=∑' k : ℕ, if T []=k then ∑ i∈Finset.range k,(w (forest [] T i)/(m*w T))*f k i (forest [] T) else 0 := by
      rw [tsum_eq_single (T [])]
      · simp [G]
      · intro k hk; simp [Ne.symm hk]
    rw [show G=(fun T => ∑' k : ℕ, if T []=k then ∑ i∈Finset.range k,(w (forest [] T i)/(m*w T))*f k i (forest [] T) else 0) from funext E]
    apply Measurable.tsum
    intro k
    refine (Finset.measurable_sum _ fun i _=>?_).ite (measurableSet_eq_fun (measurable_pi_apply []) measurable_const) measurable_const
    exact ((hw.comp ((measurable_pi_apply i).comp (measurable_forest []))).div (measurable_const.mul hw)).mul ((hf k i).comp (measurable_forest []))
  change ∫⁻ T,G T ∂spineLaw ν w = _
  rw [spineLaw,lintegral_withDensity_eq_lintegral_mul (gw ν) hw hG]
  have E : ∀ᵐ T ∂gw ν,w T*G T=F (T []) (forest [] T) := by
    filter_upwards [hwp] with T ht
    unfold G F
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc]
    congr 1
    calc
      _ = (w T*(w T)⁻¹)*(w (forest [] T i)*m⁻¹) := by
        rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hm) (Or.inl hmf)]
        ac_rfl
      _ = w (forest [] T i)/m := by rw [ENNReal.mul_inv_cancel ht.1 ht.2,one_mul,div_eq_mul_inv]
  change ∫⁻ T,w T*G T ∂gw ν = _
  rw [lintegral_congr_ae E]
  exact offspring_and_forest ν F hF

#print axioms spineLaw_probability
#print axioms spineLaw_ae_iff
#print axioms uniform_spine_step
end
end KiwiLean.S0012
