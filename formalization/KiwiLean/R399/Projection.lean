import KiwiLean.R399.Traces
import KiwiLean.R399.OneInclusion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# R399 §3: averaging the projection error

For each group of rows agreeing on a sample, use the coordinatewise
majority word. It need not occur among the rows. For each new column x
the number of errors is exactly the weighted edge count in direction x
on the enlarged sample. A bijection of flags (sample, new column) with
(enlarged sample, deleted column) proves the averaging estimate.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399.Projection

open OneInclusion

variable {C R : Type*} (row : R → C → Prop) (F : Finset R)
    (X S T : Finset C)

/-- Number of rows with the indicated trace. -/
def mult : ℕ := (F.filter fun u => trace row X u = S).card

/-- Predicted bit outside the sample S for the group of trace T. -/
def predict (x : C) : Prop :=
  mult row F (insert x S) T ≤ mult row F (insert x S) (insert x T)

/-- Positions missed by the majority prediction in the row's group. -/
def errors (u : R) : Finset C :=
  (X \ S).filter fun x => row u x ≠ predict row F S (trace row S u) x

theorem mem_errors {u : R} {x : C} :
    x ∈ errors row F X S u ↔ x ∈ X ∧ x ∉ S ∧
      row u x ≠ predict row F S (trace row S u) x := by
  simp [errors,and_assoc]

private theorem trace_insert (x : C) (u : R) :
    trace row (insert x S) u =
      if row u x then insert x (trace row S u) else trace row S u := by
  simp only [trace,filter_insert]

private theorem trace_insert_zero {x : C} (hx : x ∉ T) (u : R) :
    trace row (insert x S) u = T ↔ trace row S u = T ∧ ¬row u x := by
  rw [trace_insert]
  split
  · rename_i h
    exact iff_of_false (fun he => hx (he ▸ mem_insert_self _ _)) (fun he => he.2 h)
  · rename_i h
    exact (and_iff_left h).symm

private theorem trace_insert_one {x : C} (hx : x ∉ S) (hT : T ⊆ S) (u : R) :
    trace row (insert x S) u = insert x T ↔ trace row S u = T ∧ row u x := by
  have hn : x ∉ trace row S u := fun h => hx ((mem_trace row).mp h).1
  rw [trace_insert]
  split
  · rename_i h
    rw [and_iff_left h]
    refine ⟨fun he => ?_,congrArg (insert x)⟩
    simpa only [erase_insert hn,erase_insert (notMem_mono hT hx)]
      using congrArg (fun U : Finset C => U.erase x) he
  · rename_i h
    exact iff_of_false (fun he => hn (he.symm ▸ mem_insert_self _ _)) (fun he => h he.2)

private theorem fiber_error {x : C} (hx : x ∉ S) (hT : T ⊆ S) :
    ((F.filter (fun u => row u x ≠ predict row F S (trace row S u) x)).filter
        fun u => trace row S u = T).card =
      min (mult row F (insert x S) T) (mult row F (insert x S) (insert x T)) := by
  by_cases hp : predict row F S T x
  · rw [min_eq_left hp]
    apply congrArg Finset.card
    ext u
    simp only [mem_filter,trace_insert_zero row S T (notMem_mono hT hx)]
    by_cases h : trace row S u = T <;> simp [h,hp]
  · rw [min_eq_right (not_le.mp hp).le]
    apply congrArg Finset.card
    ext u
    simp only [mem_filter,trace_insert_one row S T hx hT]
    by_cases h : trace row S u = T <;> simp [h,hp]

private theorem column_error {x : C} (hx : x ∉ S) :
    (F.filter fun u => row u x ≠ predict row F S (trace row S u) x).card =
      edgeWeight (insert x S) (mult row F (insert x S)) x := by
  rw [edgeWeight,erase_insert hx,card_eq_sum_card_fiberwise
    (f := trace row S) (t := S.powerset) (fun u _ => mem_powerset.mpr (filter_subset _ _))]
  exact sum_congr rfl fun T hT => fiber_error row F S T hx (mem_powerset.mp hT)

theorem sample_error :
    (∑ u ∈ F, (errors row F X S u).card) =
      ∑ x ∈ X \ S, edgeWeight (insert x S) (mult row F (insert x S)) x := by
  have he : (∑ u ∈ F, (errors row F X S u).card) =
      ∑ x ∈ X \ S, (F.filter fun u =>
        row u x ≠ predict row F S (trace row S u) x).card := by
    simp only [errors,card_filter]
    rw [sum_comm]
  exact he.trans (sum_congr rfl fun _ hx => column_error row F S (mem_sdiff.mp hx).2)

private theorem flags (m : ℕ) (f : Finset C → C → ℕ) :
    (∑ S ∈ X.powersetCard m, ∑ x ∈ X \ S, f (insert x S) x) =
      ∑ T ∈ X.powersetCard (m+1), ∑ x ∈ T, f T x := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨insert z.2 z.1,z.2⟩)
    (fun z _ => ⟨z.1.erase z.2,z.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hS,hx⟩ := mem_sigma.mp hz
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hx
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hy hs,
      by rw [card_insert_of_notMem hn,hc]⟩,mem_insert_self _ _⟩
  · intro z hz
    obtain ⟨hT,hx⟩ := mem_sigma.mp hz
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans ht,
      by rw [card_erase_of_mem hx,hc,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨ht hx,notMem_erase _ _⟩⟩
  · intro z hz
    exact Sigma.ext (erase_insert (mem_sdiff.mp (mem_sigma.mp hz).2).2) (HEq.rfl)
  · intro z hz
    exact Sigma.ext (insert_erase (mem_sigma.mp hz).2) (HEq.rfl)

private theorem mult_mass :
    (∑ T ∈ S.powerset, mult row F S T) = F.card :=
  (card_eq_sum_card_fiberwise (s := F) (t := S.powerset)
    (f := trace row S) (fun _ _ => mem_powerset.mpr (filter_subset _ _))).symm

private theorem shattered_card (hT : T ⊆ S) (hs : Shattered S (mult row F S) T) :
    2^T.card ≤ (F.image (trace row T)).card := by
  rw [← card_powerset]
  refine card_le_card fun U hU => ?_
  obtain ⟨V,_,hp,he⟩ := hs U (mem_powerset.mp hU)
  obtain ⟨u,hu⟩ := card_pos.mp hp
  obtain ⟨hu',he'⟩ := mem_filter.mp hu
  refine mem_image.mpr ⟨u,hu',?_⟩
  rw [← he,← he']
  ext x
  simp only [mem_inter,mem_trace]
  exact ⟨fun h => ⟨h.1,hT h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

/-- Uniform m-subset projection bound, in integer (sum) form. -/
theorem sum_error {d : ℕ} (h : ∀ T ⊆ X, 2^T.card ≤ (F.image (trace row T)).card → T.card ≤ d)
    (m : ℕ) :
    (∑ S ∈ X.powersetCard m, ∑ u ∈ F, (errors row F X S u).card) ≤
      X.card.choose (m+1) * (d * F.card) := by
  simp_rw [sample_error]
  rw [flags X m (fun U => edgeWeight U (mult row F U)),← card_powersetCard]
  refine sum_le_card_nsmul _ _ _ (fun S hS => ?_)
  rw [← mult_mass row F S]
  exact weighted_bound S _ fun T hT h' =>
    h T (hT.trans (mem_powersetCard.mp hS).1) (shattered_card row F S T hT h')

/-- There is a sample with average majority loss at most
d·(N−m)/(m+1) per row. -/
theorem exists_projection {d m : ℕ}
    (h : ∀ T ⊆ X, 2^T.card ≤ (F.image (trace row T)).card → T.card ≤ d)
    (hm : m ≤ X.card) :
    ∃ S ⊆ X, S.card = m ∧
      (m+1) * (∑ u ∈ F, (errors row F X S u).card) ≤ (X.card-m) * (d * F.card) := by
  by_contra! hbad
  have hlt : (∑ _S ∈ X.powersetCard m, (X.card-m) * (d * F.card)) <
      ∑ S ∈ X.powersetCard m, (m+1) * (∑ u ∈ F, (errors row F X S u).card) := by
    refine sum_lt_sum_of_nonempty (powersetCard_nonempty.mpr hm) fun S hS => ?_
    exact hbad S (mem_powersetCard.mp hS).1 (mem_powersetCard.mp hS).2
  rw [sum_const,card_powersetCard,nsmul_eq_mul,Nat.cast_id,← mul_sum,
    ← Nat.mul_assoc,← Nat.choose_succ_right_eq,Nat.mul_comm _ (m+1),Nat.mul_assoc] at hlt
  exact hlt.not_ge (Nat.mul_le_mul_left _ (sum_error row F X h m))

end KiwiLean.R399.Projection
