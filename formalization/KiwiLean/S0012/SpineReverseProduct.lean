import KiwiLean.S0012.SpineStepLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FunProp

/-! Exact one-step factorization of the stationary reverse spine.
The selected descendant tree is distributed according to the W-biased
law and is independent of the total weight of the other children. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def wholeForestLaw : Measure (ℕ→Tree) := Measure.infinitePi (fun _ : ℕ=>gw ν)

def sideWeight (w : Tree→ℝ) (k i : ℕ) (X : ℕ→Tree) : ℝ :=
  ∑ j : ((Finset.range k).erase i),w (X j.val)

theorem measurable_sideWeight (w : Tree→ℝ) (hw : Measurable w) (k i : ℕ) :
    Measurable (sideWeight w k i) := by
  unfold sideWeight
  exact Finset.measurable_sum _ fun j _=> hw.comp (measurable_pi_apply j.val)

theorem forest_side_independent (w : Tree→ℝ) (hw : Measurable w) (k i : ℕ) :
    IndepFun (fun X : ℕ→Tree=>X i) (sideWeight w k i) (wholeForestLaw ν) := by
  let I : Finset ℕ := {i}
  let J := (Finset.range k).erase i
  have hd : Disjoint I J := by simp [I,J]
  have hI : iIndepFun (fun j (X : ℕ→Tree)=>X j) (wholeForestLaw ν) :=
    iIndepFun_infinitePi (X:=fun _ (T : Tree)=>T) (fun _=>measurable_id)
  have HI := hI.indepFun_finset I J hd (fun j=>measurable_pi_apply j)
  let A (Y : I→Tree) := Y ⟨i,by simp [I]⟩
  let B (Y : J→Tree) := ∑ j : J,w (Y j)
  have hA : Measurable A := measurable_pi_apply _
  have hB : Measurable B := Finset.measurable_sum _ fun j _=>hw.comp (measurable_pi_apply j)
  exact HI.comp hA hB

/-- Literal factorization for every chosen-tree test and every side-weight
test, before combining the parent offspring law over all degrees. -/
theorem reverse_side_factor (w : Tree→ℝ) (hw : Measurable w)
    (f : Tree→ℝ≥0∞) (hf : Measurable f) (g : ℝ→ℝ≥0∞) (hg : Measurable g)
    (k i : ℕ) :
    ∫⁻ X, (ENNReal.ofReal (w (X i))*f (X i))*g (sideWeight w k i X) ∂wholeForestLaw ν =
      (∫⁻ U,f U ∂spineLaw ν (fun T=>ENNReal.ofReal (w T)))*
        ∫⁻ X,g (sideWeight w k i X) ∂wholeForestLaw ν := by
  let F (T : Tree) := ENNReal.ofReal (w T)*f T
  have hF : Measurable F := hw.ennreal_ofReal.mul hf
  have hInd := (forest_side_independent ν w hw k i).comp hF hg
  have H := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hF.comp (measurable_pi_apply i)) (hg.comp (measurable_sideWeight w hw k i)) hInd
  change (∫⁻ X,F (X i)*g (sideWeight w k i X) ∂wholeForestLaw ν) =
    (∫⁻ X,F (X i) ∂wholeForestLaw ν)*(∫⁻ X,g (sideWeight w k i X) ∂wholeForestLaw ν) at H
  change (∫⁻ X,F (X i)*g (sideWeight w k i X) ∂wholeForestLaw ν) = _
  rw [H]
  rw [show (∫⁻ X : ℕ→Tree,F (X i) ∂wholeForestLaw ν)=∫⁻ U,F U ∂gw ν from
    (measurePreserving_eval_infinitePi (fun _ : ℕ=>gw ν) i).lintegral_comp hF]
  rw [spineLaw,lintegral_withDensity_eq_lintegral_mul (gw ν) hw.ennreal_ofReal hf]
  rfl

/-- The actual one-step reversed pair factorizes, with an explicit
offspring/side-forest marginal for the innovation. This identity is valid
for arbitrary nonnegative measurable tests, not just for moments. -/
theorem reverse_spine_product (w : Tree→ℝ) (hw : Measurable w)
    (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (m : ℝ≥0∞) (hm : m≠0) (hmf : m≠∞)
    (f : Tree→ℝ≥0∞) (hf : Measurable f) (g : ℝ→ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ T,∑ i∈Finset.range (T []),
      (ENNReal.ofReal (w (forest [] T i))/(m*ENNReal.ofReal (w T)))*
        (f (forest [] T i)*g (sideWeight w (T []) i (forest [] T)))
      ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)) =
      (∫⁻ U,f U ∂spineLaw ν (fun T=>ENNReal.ofReal (w T)))*
        ∑' k : ℕ,ν {k}*∑ i∈Finset.range k,
          (∫⁻ X,g (sideWeight w k i X) ∂wholeForestLaw ν)/m := by
  have hp : ∀ᵐ T ∂gw ν,ENNReal.ofReal (w T)≠0 ∧ ENNReal.ofReal (w T)≠∞ := by
    filter_upwards [hwp] with T ht
    exact ⟨ne_of_gt (ENNReal.ofReal_pos.mpr ht),ENNReal.ofReal_ne_top⟩
  let F (k i : ℕ) (X : ℕ→Tree) := f (X i)*g (sideWeight w k i X)
  have hF (k i : ℕ) : Measurable (F k i) :=
    (hf.comp (measurable_pi_apply i)).mul (hg.comp (measurable_sideWeight w hw k i))
  rw [uniform_spine_step ν (fun U=>ENNReal.ofReal (w U)) hw.ennreal_ofReal hp m hm hmf F hF]
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  let L := ∫⁻ U,f U ∂spineLaw ν (fun T=>ENNReal.ofReal (w T))
  have e : (∫⁻ X,∑ i∈Finset.range k,
    (ENNReal.ofReal (w (X i))/m)*F k i X ∂wholeForestLaw ν) =
    L*∑ i∈Finset.range k,(∫⁻ X,g (sideWeight w k i X) ∂wholeForestLaw ν)/m := by
    rw [lintegral_finsetSum (f:=fun i (X : ℕ→Tree)=>(ENNReal.ofReal (w (X i))/m)*F k i X) _ (fun i _=>
      ((hw.comp (measurable_pi_apply i)).ennreal_ofReal.div measurable_const).mul (hF k i)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have eq (X : ℕ→Tree) : (ENNReal.ofReal (w (X i))/m)*F k i X =
        m⁻¹*((ENNReal.ofReal (w (X i))*f (X i))*g (sideWeight w k i X)) := by
      unfold F
      rw [div_eq_mul_inv]
      ac_rfl
    simp_rw [eq]
    have hM : Measurable (fun X : ℕ→Tree=>(ENNReal.ofReal (w (X i))*f (X i))*g (sideWeight w k i X)) :=
      ((hw.comp (measurable_pi_apply i)).ennreal_ofReal.mul
        (hf.comp (measurable_pi_apply i))).mul (hg.comp (measurable_sideWeight w hw k i))
    rw [lintegral_const_mul _ hM,
      reverse_side_factor ν w hw f hf g hg k i,div_eq_mul_inv]
    unfold L
    ac_rfl
  change ν {k}*(∫⁻ X,∑ i∈Finset.range k,(ENNReal.ofReal (w (X i))/m)*F k i X ∂wholeForestLaw ν)=_
  rw [e]
  unfold L
  ac_rfl

#print axioms forest_side_independent
#print axioms reverse_side_factor
#print axioms reverse_spine_product
end
end KiwiLean.S0012
