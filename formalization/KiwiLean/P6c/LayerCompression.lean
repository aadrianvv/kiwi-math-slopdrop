import Mathlib

/-! Union/intersection compression of the neighborhoods of upper-layer
points preserves all lower-layer degrees. It improves every conditional
labeling count at once and terminates at a nested family. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]

def compressPair (F : B → Finset A) (b c j : B) : Finset A :=
  if j=b then F b ∪ F c else if j=c then F b ∩ F c else F j

def layerDegree (F : B → Finset A) (a : A) : ℕ :=
  ∑ b : B, if a ∈ F b then 1 else 0

def fiberSize (F : B → Finset A) (cap : ℕ) (w : A → ℕ) : ℕ :=
  ∏ b : B, (cap - (F b).sup w)

def nestingEnergy (F : B → Finset A) : ℕ := ∑ b : B, (F b).card^2

private theorem sum_pair {C : Type*} [AddCommMonoid C] (f : B → C)
    (b c : B) (h : b ≠ c) :
    ∑ j : B, f j = (∑ j ∈ (univ.erase b).erase c, f j) + f c + f b := by
  have hc : c ∈ (univ : Finset B).erase b := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [sum_erase_add _ _ hc,sum_erase_add _ _ (mem_univ b)]

private theorem prod_pair {C : Type*} [CommMonoid C] (f : B → C)
    (b c : B) (h : b ≠ c) :
    ∏ j : B, f j = (∏ j ∈ (univ.erase b).erase c, f j) * f c * f b := by
  have hc : c ∈ (univ : Finset B).erase b := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [prod_erase_mul _ _ hc,prod_erase_mul _ _ (mem_univ b)]

theorem compressPair_degree (F : B → Finset A) (b c : B) (h : b ≠ c) (a : A) :
    layerDegree (compressPair F b c) a = layerDegree F a := by
  unfold layerDegree
  rw [sum_pair _ b c h,sum_pair _ b c h]
  have hRest :
      ∑ j ∈ (univ.erase b).erase c, (if a ∈ compressPair F b c j then (1:ℕ) else 0) =
      ∑ j ∈ (univ.erase b).erase c, (if a ∈ F j then (1:ℕ) else 0) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjc := (mem_erase.mp hj).1
    have hjb := (mem_erase.mp (mem_erase.mp hj).2).1
    simp [compressPair,hjb,hjc]
  rw [hRest]
  by_cases hb : a ∈ F b <;> by_cases hc : a ∈ F c <;>
    simp [compressPair,h.symm,hb,hc,Nat.add_assoc]

/-- At fixed lower labels, replacing two neighborhoods by their union
and intersection does not decrease the product of allowable label counts. -/
theorem compressPair_fiber_le (F : B → Finset A) (b c : B) (h : b ≠ c)
    (cap : ℕ) (w : A → ℕ) :
    fiberSize F cap w ≤ fiberSize (compressPair F b c) cap w := by
  unfold fiberSize
  rw [prod_pair _ b c h,prod_pair _ b c h]
  have hRest :
      ∏ j ∈ (univ.erase b).erase c, (cap-(compressPair F b c j).sup w) =
      ∏ j ∈ (univ.erase b).erase c, (cap-(F j).sup w) := by
    refine prod_congr rfl fun j hj ↦ ?_
    have hjc := (mem_erase.mp hj).1
    have hjb := (mem_erase.mp (mem_erase.mp hj).2).1
    simp [compressPair,hjb,hjc]
  rw [hRest]
  simp only [compressPair,ite_true,ite_eq_right h.symm]
  rw [mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Finset.sup_union]
  rcases le_total ((F b).sup w) ((F c).sup w) with hb | hc
  · rw [sup_eq_right.mpr hb,mul_comm (cap-(F c).sup w)]
    have hi : (F c ∩ F b).sup w ≤ (F b).sup w := sup_mono inter_subset_right
    have h' : (F b ∩ F c).sup w ≤ (F b).sup w := by simpa [inter_comm] using hi
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [sup_eq_left.mpr hc]
    have hi : (F b ∩ F c).sup w ≤ (F c).sup w := sup_mono inter_subset_right
    exact Nat.mul_le_mul_right _ (by omega)

theorem compressPair_energy_lt (F : B → Finset A) (b c : B) (h : b ≠ c)
    (hb : ¬ F b ⊆ F c) (hc : ¬ F c ⊆ F b) :
    nestingEnergy F < nestingEnergy (compressPair F b c) := by
  let S := F b
  let T := F c
  have hs : 0 < (S \ T).card := card_pos.mpr (sdiff_nonempty.mpr hb)
  have ht : 0 < (T \ S).card := card_pos.mpr (sdiff_nonempty.mpr hc)
  have hS : S.card = (S \ T).card + (S ∩ T).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext a
      simp only [mem_union,mem_sdiff,mem_inter]
      tauto
    · exact Finset.disjoint_left.mpr fun a ha hin ↦ (mem_sdiff.mp ha).2 (mem_inter.mp hin).2
  have hT : T.card = (T \ S).card + (S ∩ T).card := by
    rw [inter_comm S T,← card_union_of_disjoint]
    · congr 1
      ext a
      simp only [mem_union,mem_sdiff,mem_inter]
      tauto
    · exact Finset.disjoint_left.mpr fun a ha hin ↦ (mem_sdiff.mp ha).2 (mem_inter.mp hin).2
  have hU : (S ∪ T).card = (S \ T).card + (T \ S).card + (S ∩ T).card := by
    have H := card_union_add_card_inter S T
    omega
  unfold nestingEnergy
  rw [sum_pair _ b c h,sum_pair _ b c h]
  have hRest :
      ∑ j ∈ (univ.erase b).erase c, (compressPair F b c j).card^2 =
      ∑ j ∈ (univ.erase b).erase c, (F j).card^2 := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjc := (mem_erase.mp hj).1
    have hjb := (mem_erase.mp (mem_erase.mp hj).2).1
    simp [compressPair,hjb,hjc]
  rw [hRest]
  simp only [compressPair,ite_true,ite_eq_right h.symm]
  change _ + T.card^2 + S.card^2 < _ + (S ∩ T).card^2 + (S ∪ T).card^2
  rw [hS,hT,hU]
  nlinarith only [Nat.mul_pos hs ht]

variable [Fintype A]

/-- There is a nested family with the same lower-layer degrees that
dominates every finite labeling fiber of the original family. -/
theorem exists_nested_dominating_fibers (F : B → Finset A) :
    ∃ G : B → Finset A,
      (∀ a, layerDegree G a = layerDegree F a) ∧
      (∀ b c, G b ⊆ G c ∨ G c ⊆ G b) ∧
      ∀ cap w, fiberSize F cap w ≤ fiberSize G cap w := by
  classical
  let feasible (G : B → Finset A) : Prop :=
    (∀ a, layerDegree G a = layerDegree F a) ∧
    ∀ cap w, fiberSize F cap w ≤ fiberSize G cap w
  let S : Finset (B → Finset A) := univ.filter feasible
  have hS : S.Nonempty := ⟨F,mem_filter.mpr ⟨mem_univ _,fun _ ↦ rfl,fun _ _ ↦ le_rfl⟩⟩
  obtain ⟨G,hG,hmax⟩ := Finset.exists_max_image S nestingEnergy hS
  have hFeasible : feasible G := (mem_filter.mp hG).2
  refine ⟨G,hFeasible.1,?_,hFeasible.2⟩
  intro b c
  by_contra! h
  have hbc : b ≠ c := by
    rintro rfl
    exact h.1 Subset.rfl
  let H := compressPair G b c
  have hH : H ∈ S := mem_filter.mpr ⟨mem_univ _,
    fun a ↦ (compressPair_degree G b c hbc a).trans (hFeasible.1 a),
    fun cap w ↦ (hFeasible.2 cap w).trans (compressPair_fiber_le G b c hbc cap w)⟩
  exact (compressPair_energy_lt G b c hbc h.1 h.2).not_ge (hmax H hH)

#print axioms exists_nested_dominating_fibers
end
end KiwiLean.P6c
