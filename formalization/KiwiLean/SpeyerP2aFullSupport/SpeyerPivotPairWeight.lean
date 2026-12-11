module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotWeightFactor

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set
open scoped BigOperators Classical
variable {m n : ℕ}

noncomputable def allAxisWeight {k : ℕ} (T : Fin k → ℝˣ) (u v : ℝ) (B : Set (Fin k)) : ℝ :=
  ∏ i, axisWeight u v (T i) (bitVec B i)

theorem weighted_actual_pivot_pair (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (T : Fin (m+n+1) → ℝˣ) (hT : T r=1)
    (u v a l h d : ℝ) (B : Set (Fin (m+1))) (C : Set (Fin (n+1)))
    (E : a = (if ¬(p∈B ∧ q∈C) then l else 0) + (if p∈B ∨ q∈C then h else 0) -
        (if (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C) then d else 0)) :
    let U := pivotTorusLeft p r T
    let V := pivotTorusRight q r T
    let F := pivotIndexLeft p r '' B
    let G := pivotIndexRight q r '' C
    allAxisWeight U u v B * allAxisWeight V u v C * a =
      (1+v)*(if ¬(p∈B ∧ q∈C) then allAxisWeight T u v (F ∪ G)*l else 0) +
      (1+u)*(if p∈B ∨ q∈C then allAxisWeight T u v (parallelMerge r F G)*h else 0) -
      (1+v)*(1+u)*(if (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C)
        then offPivotWeight r T u v ((F ∪ G) \ {r})*d else 0) := by
  intro U V F G
  let W := offPivotWeight p U u v B * offPivotWeight q V u v C
  have HL (H : ¬(p∈B ∧ q∈C)) : offPivotWeight r T u v (F ∪ G) = W :=
    merge_off_pivot_weight p q r T u v 0 B C _ (pivot_series_bits p q r B C H)
  have HR (H : p∈B ∨ q∈C) : offPivotWeight r T u v (parallelMerge r F G) = W :=
    merge_off_pivot_weight p q r T u v 1 B C _ (pivot_parallel_bits p q r B C H)
  have HM (H : (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C)) : offPivotWeight r T u v ((F ∪ G) \ {r}) = W :=
    merge_off_pivot_weight p q r T u v 1 B C _ (pivot_twoSum_bits p q r B C H)
  have LS (H : ¬(p∈B ∧ q∈C)) :
      bitVec (F ∪ G) r = bitVec B p + bitVec C q := by
    simpa [mergedBits] using congrFun (pivot_series_bits p q r B C H) r
  have RS (H : p∈B ∨ q∈C) :
      bitVec (parallelMerge r F G) r = bitVec B p + bitVec C q - 1 := by
    simpa [mergedBits] using congrFun (pivot_parallel_bits p q r B C H) r
  have u1 : U p=1 := by simp [U,pivotLeft_char,hT]
  have v1 : V q=1 := by simp [V,pivotRight_char,hT]
  rw [E]
  unfold allAxisWeight
  rw [split_pivot_weight p, split_pivot_weight q]
  by_cases hb : p∈B <;> by_cases hc : q∈C
  · have H : p∈B ∨ q∈C := Or.inl hb
    simp only [hb,hc,true_and,not_true_eq_false,true_or,ite_false,ite_true]
    rw [split_pivot_weight r, RS H, HR H]
    simp [bitVec,hb,hc,axisWeight,u1,v1,hT,W]; ring
  · have H₁ : ¬(p∈B ∧ q∈C) := fun z => hc z.2
    have H₂ : p∈B ∨ q∈C := Or.inl hb
    simp only [hb,hc,and_false,not_false_eq_true,true_or,ite_true,true_and]
    rw [split_pivot_weight r _ _ _ (F ∪ G), split_pivot_weight r _ _ _ (parallelMerge r F G),
      HL H₁, HR H₂, HM ⟨H₂,H₁⟩, LS H₁, RS H₂]
    simp [bitVec,hb,hc,axisWeight,u1,v1,hT,W]; ring
  · have H₁ : ¬(p∈B ∧ q∈C) := fun z => hb z.1
    have H₂ : p∈B ∨ q∈C := Or.inr hc
    simp only [hb,hc,false_and,not_false_eq_true,false_or,ite_true,true_and]
    rw [split_pivot_weight r _ _ _ (F ∪ G), split_pivot_weight r _ _ _ (parallelMerge r F G),
      HL H₁, HR H₂, HM ⟨H₂,H₁⟩, LS H₁, RS H₂]
    simp [bitVec,hb,hc,axisWeight,u1,v1,hT,W]; ring
  · have H : ¬(p∈B ∧ q∈C) := fun z => hb z.1
    simp only [hb,hc,false_and,not_false_eq_true,false_or,ite_true,ite_false]
    rw [split_pivot_weight r, HL H, LS H]
    simp [bitVec,hb,hc,axisWeight,u1,v1,hT,W]; ring

#print axioms weighted_actual_pivot_pair
end KiwiLean.Speyer.Structure
