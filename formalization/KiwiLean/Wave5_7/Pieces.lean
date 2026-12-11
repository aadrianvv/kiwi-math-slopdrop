import KiwiLean.Wave5_7.Replace
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace KiwiLean.Wave5_7

open Relation Finset
variable {V E I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
  (ends : E → V × V) (part : E → I)

def partEdges (F : Finset E) (i : I) := F.filter fun e => part e = i

omit [Fintype I] in
theorem partEdges_subset (F : Finset E) (i : I) : partEdges part F i ⊆ F :=
  Finset.filter_subset _ _

omit [Fintype I] in
theorem partEdges_mono {F S : Finset E} (h : F ⊆ S) (i : I) :
    partEdges part F i ⊆ partEdges part S i := by
  intro e he
  obtain ⟨hF,hI⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h hF,hI⟩

theorem partEdges_card_sum (F : Finset E) :
    ∑ i : I, (partEdges part F i).card = F.card := by
  unfold partEdges
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

omit [Fintype I] in
omit [Fintype V] in
theorem partEdges_reaches {F : Finset E} {a b : V} (h : reaches ends F a b) :
    ReflTransGen (fun x y => ∃ i, subEdge ends (partEdges part F i) x y) a b := by
  refine ReflTransGen.mono ?_ a b h
  rintro x y ⟨e,he,hxy⟩
  exact ⟨part e,e,Finset.mem_filter.mpr ⟨he,rfl⟩,hxy⟩

noncomputable def retainParts (S : Finset E) (core : Finset I) (A : I → Finset V) (L : ℕ) :
    Finset E := by
  classical
  exact Finset.univ.biUnion fun i => if i ∈ core then partEdges part S i
    else retainInterface ends (partEdges part S i) (A i) L

noncomputable def replaceParts (F S : Finset E) (core : Finset I) (A : I → Finset V) (L : ℕ) :
    Finset E := by
  classical
  exact Finset.univ.biUnion fun i => if i ∈ core then partEdges part F i
    else localReplacement ends (partEdges part F i) (partEdges part S i) (A i) L

omit [Fintype V] in
theorem retainParts_subset (S : Finset E) (core : Finset I) (A : I → Finset V) (L : ℕ) :
    retainParts ends part S core A L ⊆ S := by
  classical
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  apply partEdges_subset part S i
  split at hi
  · exact hi
  · exact retainInterface_subset ends _ _ _ hi

theorem replaceParts_subset {F S : Finset E} (hF : F ⊆ S) (core : Finset I)
    (A : I → Finset V) (L : ℕ) :
    replaceParts ends part F S core A L ⊆ retainParts ends part S core A L := by
  classical
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  apply Finset.mem_biUnion.mpr
  use i, Finset.mem_univ _
  by_cases h : i ∈ core
  · simp only [ite_eq_left h] at hi ⊢
    exact partEdges_mono part hF i hi
  · simp only [ite_eq_right h] at hi ⊢
    exact localReplacement_subset ends _ _ _ _ hi

theorem replaceParts_card {F S : Finset E} (hF : F ⊆ S) {L : ℕ} (hL : F.card ≤ L)
    (core : Finset I) (A : I → Finset V) :
    (replaceParts ends part F S core A L).card ≤ F.card := by
  classical
  refine (Finset.card_biUnion_le.trans ?_).trans_eq (partEdges_card_sum part F)
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact localReplacement_card ends (A i) (partEdges_mono part hF i)
      ((Finset.card_le_card (partEdges_subset part F i)).trans hL)

omit [Fintype V] in
theorem retainParts_card (S : Finset E) (core : Finset I) (A : I → Finset V)
    (L M W : ℕ) (hCore : ∀ i ∈ core, (partEdges part S i).card ≤ M)
    (hOther : ∀ i ∉ core, (A i).card ≤ W) :
    (retainParts ends part S core A L).card ≤ core.card * M +
      (Fintype.card I - core.card) * (2^W * L) := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  have HH : ∀ i : I,
      (if i ∈ core then partEdges part S i else retainInterface ends (partEdges part S i) (A i) L).card
        ≤ if i ∈ core then M else 2^W * L := by
    intro i
    by_cases h : i ∈ core
    · simpa only [ite_eq_left h] using hCore i h
    · simp only [ite_eq_right h]
      exact (retainInterface_card ends _ _ _).trans
        (Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by decide) (hOther i h)))
  refine (Finset.sum_le_sum (fun i _ => HH i)).trans ?_
  rw [Finset.sum_ite]
  simp [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset]

theorem replaceParts_connects {F S : Finset E} (hF : F ⊆ S) {L : ℕ} (hL : F.card ≤ L)
    (core : Finset I) (A : I → Finset V) (T : Finset V)
    (hShared : ∀ i j x y z, i ≠ j →
      subEdge ends (partEdges part S i) x y → subEdge ends (partEdges part S j) y z →
      y ∈ A i ∧ y ∈ A j)
    (hTerm : ∀ i x y, subEdge ends (partEdges part S i) x y →
      (x ∈ T → x ∈ A i) ∧ (y ∈ T → y ∈ A i))
    (hConn : connects ends F T) :
    connects ends (replaceParts ends part F S core A L) T := by
  classical
  intro a ha b hb
  apply reachable_of_piece_replacement
    (fun i => subEdge ends (partEdges part F i)) (fun i x => x ∈ A i) (· ∈ T) _ _ _ _ ha hb
    (partEdges_reaches ends part (hConn a ha b hb))
  · intro i j x y z hij hxy hyz
    exact hShared i j x y z hij (subEdge_mono ends (partEdges_mono part hF i) x y hxy)
      (subEdge_mono ends (partEdges_mono part hF j) y z hyz)
  · intro i x y hxy
    exact hTerm i x y (subEdge_mono ends (partEdges_mono part hF i) x y hxy)
  · intro i x y hx hy hxy
    by_cases h : i ∈ core
    · refine reaches_mono ends ?_ x y hxy
      intro e he
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simpa only [ite_eq_left h] using he⟩
    · have h' := localReplacement_preserves ends (partEdges_mono part hF i)
        ((Finset.card_le_card (partEdges_subset part F i)).trans hL) hx hy hxy
      refine reaches_mono ends ?_ x y h'
      intro e he
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simpa only [ite_eq_right h] using he⟩

#print axioms replaceParts_connects
end KiwiLean.Wave5_7
