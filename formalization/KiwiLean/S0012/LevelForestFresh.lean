import KiwiLean.S0012.GenerationPast
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! True independent whole-subtree forest at the actual finite generation.
A fixed address set of equal depth uses pairwise disjoint Ulam coordinates,
all outside the sigma-field determining that generation. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def levelForest (A : Finset Address) (T : Tree) (v : A) : Tree := below T v.val

theorem measurable_levelForest (A : Finset Address) : Measurable (levelForest A) :=
  measurable_pi_iff.mpr fun v=>measurable_below v.val

private theorem equal_depth_append_inj (A : Finset Address) (n : ℕ)
    (hA : ∀ v∈A,v.length=n) : Function.Injective (fun p : A×Address => p.1.val++p.2) := by
  rintro ⟨v,u⟩ ⟨w,z⟩ he
  have hv := hA v.val v.property
  have hw := hA w.val w.property
  have e := congrArg (List.take n) he
  have ev : (v.val++u).take n=v.val := by rw [←hv,List.take_append_length]
  have ew : (w.val++z).take n=w.val := by rw [←hw,List.take_append_length]
  rw [ev,ew] at e
  have e' : v=w := Subtype.ext e
  subst w
  exact Prod.ext rfl (List.append_cancel_left he)

/-- The actual ordered forest of all subtrees rooted at an equal-depth set
of vertices is an iid product, not just marginal independence. -/
theorem levelForest_preserving (A : Finset Address) (n : ℕ) (hA : ∀ v∈A,v.length=n) :
    MeasurePreserving (levelForest A) (gw ν) (Measure.infinitePi (fun _ : A=>gw ν)) where
  measurable := measurable_levelForest A
  map_eq := by
    let f := fun T : Tree => fun p : A×Address=>T (p.1.val++p.2)
    have h : (gw ν).map f=Measure.infinitePi (fun _ : A×Address=>ν) :=
      Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : Address=>ν) (equal_depth_append_inj A n hA)
    have hf : Measurable f := measurable_pi_iff.mpr fun p=>measurable_pi_apply _
    have e : levelForest A=(MeasurableEquiv.curry A Address ℕ)∘f := by funext T v u; simp [levelForest,below,f]
    rw [e,← Measure.map_map (MeasurableEquiv.curry A Address ℕ).measurable hf,h]
    exact Measure.infinitePi_map_curry (fun (_ : A) (_ : Address)=>ν)

theorem levelForest_measurable_future (A : Finset Address) (n : ℕ) (hA : ∀ v∈A,v.length=n) :
    Measurable[coords (beforeLevel n)ᶜ] (levelForest A) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (fun T : Tree=>fun v:A=>fun u:Address=>T (v.val++u)) _≤_
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le; intro v
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le; intro u
  exact le_iSup_of_le (v.val++u) (le_iSup_of_le (show v.val++u∈(beforeLevel n)ᶜ from by
    change ¬(v.val++u).length<n
    rw [List.length_append,hA v.val v.property]; omega) le_rfl)

/-- Conditioning on the actual finite generation leaves its whole descendant
forest iid. An arbitrary nonnegative measurable test may depend on all
coordinates of every subtree simultaneously. -/
theorem weighted_levelForest_fresh (A : Finset Address) (n : ℕ) (hA : ∀ v∈A,v.length=n)
    {f : (A→Tree)→ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ T, ({T : Tree|level T n=A}.indicator (fun _=>1) T)*f (levelForest A T) ∂gw ν =
      gw ν {T|level T n=A} * ∫⁻ X,f X ∂Measure.infinitePi (fun _ : A=>gw ν) := by
  have hEvent : MeasurableSet[coords (beforeLevel n)] {T : Tree|level T n=A} :=
    (measurable_level_past n) (measurableSet_singleton A)
  have hInd := coords_independent ν (show Disjoint (beforeLevel n) (beforeLevel n)ᶜ from Set.disjoint_left.mpr fun w hw hnot => hnot hw)
  have ha : Measurable[coords (beforeLevel n)] ({T : Tree|level T n=A}.indicator (fun _=>(1:ℝ≥0∞))) := measurable_const.indicator hEvent
  have H := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (coords_le _) (coords_le _) hInd ha
    (hf.comp (levelForest_measurable_future A n hA))
  change (∫⁻ T, ({T : Tree|level T n=A}.indicator (fun _=>1) T)*f (levelForest A T) ∂gw ν)=(∫⁻ T,({T : Tree|level T n=A}.indicator (fun _=>1) T) ∂gw ν)*(∫⁻ T,f (levelForest A T) ∂gw ν) at H
  rw [H,
    (levelForest_preserving ν A n hA).lintegral_comp hf,
    lintegral_indicator (measurableSet_level_eq n A),lintegral_const,Measure.restrict_apply_univ,one_mul]

#print axioms levelForest_preserving
#print axioms weighted_levelForest_fresh
end
end KiwiLean.S0012
