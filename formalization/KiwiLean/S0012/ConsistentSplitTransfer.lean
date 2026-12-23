import KiwiLean.S0012.PrefixDimension
import KiwiLean.S0012.FlowProductBundle
import KiwiLean.S0012.LevelMass

/-! A true consistent boundary measure has the finite path product of its
own descendant one-child marginals, including zero cylinder masses. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem prependRay_prefix (v : Address) (x : BoundaryRay) :
    rayPrefix (prependRay v x).seq v.length=v := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [rayPrefix,prependRay]

theorem prepend_preimage_childCone (v : Address) (i : ℕ) :
    prependRay v ⁻¹' addressCone (v++[i])=addressCone [i] := by
  ext x
  change rayPrefix (prependRay v x).seq (v++[i]).length=v++[i] ↔ rayPrefix x.seq 1=[i]
  have h : (prependRay v x).seq v.length=x.seq 0 := by simpa using prependRay_tail v x 0
  simp [prefix_succ,prependRay_prefix,h]

theorem childCone_subset (v : Address) (i : ℕ) : addressCone (v++[i])⊆addressCone v := by
  intro x hx
  change rayPrefix x.seq (v++[i]).length=v++[i] at hx
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add,prefix_succ] at hx
  have H := congrArg List.dropLast hx
  change rayPrefix x.seq v.length=v
  simpa using H

def actualSplit (M : Tree→Measure BoundaryRay) (T : Tree) : SplitRule :=
  fun v i=> (M (below T v)).real (addressCone [i])

theorem actual_split_pathMass (M : Tree→Measure BoundaryRay) [∀ T,IsProbabilityMeasure (M T)]
    (T : Tree)
    (hCons : ∀ v,Legal T v→∀ B : Set BoundaryRay,MeasurableSet B →
      M T (B∩addressCone v)=M T (addressCone v)*M (below T v) (prependRay v ⁻¹' B)) :
    ∀ v,Legal T v→pathMass (actualSplit M T) v=(M T).real (addressCone v) := by
  intro v
  induction v using List.reverseRecOn with
  | nil =>
    intro _
    have E : addressCone []=Set.univ := by ext x; simp [addressCone]
    simp [E]
  | append_singleton v i ih =>
    intro hv
    have hl := (legal_append T v [i]).mp hv
    rw [pathMass_append_one,ih hl.1]
    unfold actualSplit
    have H := hCons v hl.1 (addressCone (v++[i])) (measurable_addressCone _)
    rw [inter_eq_left.mpr (childCone_subset v i),prepend_preimage_childCone] at H
    unfold Measure.real
    rw [H,ENNReal.toReal_mul]

theorem actual_split_sum_le_one (M : Tree→Measure BoundaryRay) [∀ T,IsProbabilityMeasure (M T)]
    (T : Tree) (v : Address) :
    ∑ i∈Finset.range (T v),actualSplit M T v i≤1 := by
  let U := below T v
  have E : level U 1=(Finset.range (T v)).image (fun i=>[i]) := by
    simp [level, U, below]
  have H := levelMass_sum_le_one (M U) U 1
  unfold levelMass at H
  rw [Finset.univ_eq_attach,Finset.sum_attach (level U 1) (fun u : Address=>(M U).real (addressCone u))] at H
  rw [E,Finset.sum_image (fun _ _ _ _ e=> by simpa using e)] at H
  exact H

#print axioms actual_split_pathMass
#print axioms actual_split_sum_le_one
end
end KiwiLean.S0012
