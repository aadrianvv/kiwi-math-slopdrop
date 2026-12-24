module

public import Mathlib.Probability.IdentDistribIndep

/-! The observations are the positions just before steps 0 through n-1.
A subsequence is indexed by a set of times, allowing repeated positions. -/
@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory

noncomputable def walk (x : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, x j

def shift (k : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun j => x (k+j)

theorem walk_add (x : ℕ → ℝ) (i j : ℕ) :
    walk x (i+j) = walk x i + walk (shift i x) j := sum_range_add x i j

open Classical in
noncomputable def lis (n : ℕ) (x : ℕ → ℝ) : ℕ :=
  (range n).powerset.sup fun s => if MonotoneOn (walk x) (s : Set ℕ) then s.card else 0

variable {x y : ℕ → ℝ} {s : Finset ℕ} {n m k r : ℕ}

lemma card_le_lis (hs : s ⊆ range n) (h : MonotoneOn (walk x) (s : Set ℕ)) :
    s.card ≤ lis n x := by
  classical
  unfold lis
  exact le_trans (by simp [h] : s.card ≤ if MonotoneOn (walk x) (s : Set ℕ) then s.card else 0)
    (Finset.le_sup (f := fun t : Finset ℕ =>
      if MonotoneOn (walk x) (t : Set ℕ) then t.card else 0) (mem_powerset.mpr hs))

lemma lis_le (h : ∀ s ⊆ range n, MonotoneOn (walk x) (s : Set ℕ) → s.card ≤ r) :
    lis n x ≤ r := by
  apply Finset.sup_le
  intro s hs
  split
  · exact h s (mem_powerset.mp hs) ‹_›
  · exact Nat.zero_le _

lemma lis_le_n (n : ℕ) (x : ℕ → ℝ) : lis n x ≤ n :=
  lis_le fun _ hs _ => (card_le_card hs).trans_eq (card_range _)

@[simp] theorem lis_zero (x : ℕ → ℝ) : lis 0 x = 0 := Nat.eq_zero_of_le_zero (lis_le_n _ _)

lemma lis_mono (x : ℕ → ℝ) (hm : m ≤ n) : lis m x ≤ lis n x :=
  lis_le fun _ hs h => card_le_lis (hs.trans (range_mono hm)) h

lemma lis_congr (h : ∀ i < n, x i = y i) : lis n x = lis n y := by
  have he (s : Finset ℕ) (hs : s ⊆ range n) : Set.EqOn (walk x) (walk y) (s : Set ℕ) := by
    intro i hi
    exact sum_congr rfl (fun j hj => h j ((mem_range.mp hj).trans (mem_range.mp (hs hi))))
  exact le_antisymm
    (lis_le fun s hs hm => card_le_lis hs (fun i hi j hj hij => by
      rw [← he s hs hi, ← he s hs hj]; exact hm hi hj hij))
    (lis_le fun s hs hm => card_le_lis hs (fun i hi j hj hij => by
      rw [he s hs hi, he s hs hj]; exact hm hi hj hij))

lemma lis_shift_le (k m : ℕ) (x : ℕ → ℝ) : lis m (shift k x) ≤ lis (k+m) x := by
  apply lis_le
  intro s hs h
  let e : ℕ ↪ ℕ := ⟨(k+·), fun _ _ h => Nat.add_left_cancel h⟩
  rw [← card_map (f := e)]
  apply card_le_lis
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact mem_range.mpr (Nat.add_lt_add_left (mem_range.mp (hs hj)) k)
  intro i hi j hj hij
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
  change walk x (k+a) ≤ walk x (k+b)
  rw [walk_add,walk_add]
  exact add_le_add_right (h ha hb (Nat.le_of_add_le_add_left hij)) _

theorem lis_add_le (k m : ℕ) (x : ℕ → ℝ) :
    lis (k+m) x ≤ lis k x + lis m (shift k x) := by
  apply lis_le
  intro s hs h
  rw [← card_filter_add_card_filter_not (s := s) (· < k)]
  refine Nat.add_le_add (card_le_lis (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
    (h.mono (show (↑(s.filter (· < k)) : Set ℕ) ⊆ s from filter_subset _ _))) ?_
  let t := s.filter (fun i => ¬i < k)
  have ht (i : ℕ) (hi : i ∈ t) : i ∈ s ∧ k ≤ i ∧ i < k+m :=
    ⟨(mem_filter.mp hi).1,le_of_not_gt (mem_filter.mp hi).2,
      mem_range.mp (hs (mem_filter.mp hi).1)⟩
  have hinj : Set.InjOn (fun i => i-k) (t : Set ℕ) := by
    intro i hi j hj he
    have := ht i hi
    have := ht j hj
    change i-k = j-k at he
    omega
  rw [← card_image_of_injOn hinj]
  apply card_le_lis
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have := ht a ha
    exact mem_range.mpr (by omega)
  intro i hi j hj hij
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  have h₁ := ht a ha
  have h₂ := ht b hb
  refine le_of_add_le_add_left (a := walk x k) ?_
  rw [← walk_add, ← walk_add, Nat.add_sub_of_le h₁.2.1, Nat.add_sub_of_le h₂.2.1]
  exact h h₁.1 h₂.1 (by omega)

theorem lis_succ_le (n : ℕ) (x : ℕ → ℝ) : lis (n+1) x ≤ lis n x + 1 :=
  (lis_add_le n 1 x).trans (Nat.add_le_add_left (lis_le_n _ _) _)

theorem measurable_walk (i : ℕ) : Measurable (fun x => walk x i) :=
  Finset.measurable_fun_sum _ (fun j _ => measurable_pi_apply j)

lemma measurable_good (s : Finset ℕ) :
    MeasurableSet {x | MonotoneOn (walk x) (s : Set ℕ)} := by
  simp only [MonotoneOn, Set.ofPred_forall]
  iterate 5 (apply MeasurableSet.iInter; intro)
  exact measurableSet_le (measurable_walk _) (measurable_walk _)

theorem measurable_lis (n : ℕ) : Measurable (lis n) := by
  classical
  unfold lis
  generalize (range n).powerset = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S hs ih =>
    simp only [Finset.sup_insert]
    exact (Measurable.ite (measurable_good s) measurable_const measurable_const).sup ih

end KiwiLean.P5a
