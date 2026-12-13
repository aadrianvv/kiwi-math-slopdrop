import KiwiLean.P5a.RecordGeometry
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! At a prescribed return ordinal, unsafe reversed histories have
at most the ordinary-word probability, with any deterministic cutoff. -/
namespace KiwiLean.P5a.Replay
open Finset Real
open scoped Classical
noncomputable section

variable {S : Word → Prop} {n i j : ℕ} {w : Word}

theorem prob_take (h : i ≤ n) (S : Word → Prop) :
    prob n (fun w ↦ S (w.take i)) = prob i S := by
  induction n with
  | zero => have hi : i = 0 := by omega
            subst i; rfl
  | succ n ih =>
    rcases (Nat.le_succ_iff.mp h) with hi | hi
    · unfold prob
      rw [av_snoc]
      have ht (b : Bool) : av n (fun w ↦ bit (S ((w ++ [b]).take i))) = prob i S := by
        refine Eq.trans ?_ (ih hi)
        exact av_congr fun w hw ↦ by
          rw [List.take_append_of_le_length (show i ≤ w.length by omega)]
      rw [ht,ht]
      unfold prob
      ring
    · subst i
      apply av_congr
      intro w hw
      change bit (S (w.take (n+1))) = bit (S w)
      rw [List.take_of_length_le hw.le]

theorem take_between (h : i ≤ j) (w : Word) :
    w.take j = w.take i ++ (w.take j).drop i := by
  have he := List.take_append_drop i (w.take j)
  rw [List.take_take,min_eq_left h] at he
  exact he.symm

theorem Free.unique (hf : Free S) (hi : i ≤ w.length) (hj : j ≤ w.length)
    (hu : S (w.take i)) (hv : S (w.take j)) : i = j := by
  have aux {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) (ha : S (w.take a))
      (hb' : S (w.take b)) : a = b := by
    have hz := hf (w.take a) ((w.take b).drop a) ha ((take_between hab w) ▸ hb')
    have hl := congrArg List.length hz
    rw [List.length_drop,List.length_take,List.length_nil] at hl
    omega
  rcases le_total i j with h | h
  · exact aux h hj hu hv
  · exact (aux h hi hv hu).symm

theorem Free.indicator (hf : Free S) (w : Word) :
    bit (hits S w) = ∑ i ∈ range (w.length+1), bit (S (w.take i)) := by
  by_cases hh : hits S w
  · rw [bit_yes hh]
    obtain ⟨p,t,rfl,hp,_⟩ := hh
    have hu : S ((p++t).take p.length) := by simpa using hp
    rw [sum_eq_single_of_mem p.length (by simp)]
    · exact (bit_yes hu).symm
    · intro j hj hne
      refine bit_no fun hj' ↦ hne (hf.unique ?_ ?_ hj' hu)
      · exact Nat.le_of_lt_succ (mem_range.mp hj)
      · simp
  · rw [bit_no hh]
    symm
    exact sum_eq_zero fun i _ ↦ bit_no fun hi ↦
      hh ⟨_,_,List.take_append_drop i w,hi,trivial⟩

theorem Free.mass (hf : Free S) (n : ℕ) :
    prob n (hits S) = ∑ i ∈ range (n+1), prob i S := by
  calc
    _ = av n (fun w ↦ ∑ i ∈ range (n+1), bit (S (w.take i))) := by
      exact av_congr fun w hw ↦ by simpa only [hw] using hf.indicator w
    _ = _ := by
      rw [av_sum n _ (fun i w ↦ bit (S (w.take i)))]
      exact sum_congr rfl fun i hi ↦ prob_take (Nat.le_of_lt_succ (mem_range.mp hi)) S

def zeroAt (w : Word) (i : ℕ) : Prop := height true (w.take i) = 0

def visits (w : Word) : ℕ :=
  ∑ i ∈ range w.length, if zeroAt w i then 1 else 0

def Return (r : ℕ) (w : Word) : Prop := height true w = 0 ∧ visits w = r

theorem visits_add (p t : Word) (h : height true p = 0) :
    visits (p++t) = visits p + visits t := by
  unfold visits
  rw [List.length_append,sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have he : zeroAt (p++t) i ↔ zeroAt p i := by
      unfold zeroAt; rw [List.take_append_of_le_length (mem_range.mp hi).le]
    rw [he]
  · apply sum_congr rfl
    intro i _
    have he : zeroAt (p++t) (p.length+i) ↔ zeroAt t i := by
      rw [zeroAt,zeroAt,List.take_append,List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left,height_add,h,zero_add]
    rw [he]

theorem return_free (r : ℕ) : Free (Return r) := by
  intro p t hp ht
  have hh := ht.2
  rw [visits_add p t hp.1,hp.2] at hh
  cases t with
  | nil => rfl
  | cons b t =>
    have hv : 0 < visits (b::t) := by
      rw [visits,List.length_cons,sum_range_succ']
      simp [zeroAt,height]
    omega

private theorem visits_last (w : Word) (hw : height true w = 0) :
    ∑ i ∈ range (w.length+1), (if zeroAt w i then 1 else 0 : ℕ) = visits w + 1 := by
  rw [sum_range_succ]
  simp [visits,zeroAt,hw]

theorem visits_reverse (hw : height true w = 0) : visits w.reverse = visits w := by
  apply Nat.add_right_cancel (m := 1)
  rw [← visits_last w hw,← visits_last w.reverse (by rwa [height_reverse]),List.length_reverse,
    ← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ w.length := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : w.length+1-1-i = w.length-i := by omega
  have hsub : w.length-(w.length-i) = i := by omega
  have hsum : height true (w.take i) + height true (w.drop i) = 0 := by
    rw [← height_add,List.take_append_drop,hw]
  have hh : zeroAt w.reverse (w.length+1-1-i) ↔ zeroAt w i := by
    unfold zeroAt
    rw [he,List.take_reverse,hsub,height_reverse]
    omega
  rw [hh]

theorem return_reverse (r : ℕ) (w : Word) : Return r w.reverse ↔ Return r w := by
  unfold Return
  rw [height_reverse]
  by_cases h : height true w = 0
  · rw [visits_reverse h]
  · simp [h]

theorem Safe.prefix {A : ℝ} {p t : Word} (h : Safe A (p++t)) : Safe A p := by
  intro o s u he
  exact h o s (u++t) (by rw [← List.append_assoc,he])

def UnsafeReturn (A : ℝ) (r : ℕ) (w : Word) :=
  Return r w ∧ ¬ Safe A w.reverse

theorem unsafe_return (n r : ℕ) (A : ℝ) :
    prob n (hits (UnsafeReturn A r)) ≤ 2*exp (-A) := by
  let T (w : Word) := Return r w ∧ ¬ Safe A w
  have hf : Free (UnsafeReturn A r) := fun p t hp ht ↦ return_free r p t hp.1 ht.1
  have hg : Free T := fun p t hp ht ↦ return_free r p t hp.1 ht.1
  have he : prob n (hits (UnsafeReturn A r)) = prob n (hits T) := by
    rw [hf.mass,hg.mass]
    apply sum_congr rfl
    intro i _
    refine Eq.trans ?_ (av_reverse i (fun w ↦ bit (T w)))
    exact av_congr fun w _ ↦ by simp only [UnsafeReturn,T,return_reverse]
  rw [he]
  refine le_trans (prob_mono ?_) (unsafe_bound n A)
  rintro _ _ ⟨p,t,rfl,hp,_⟩ hs
  exact hp.2 hs.prefix

#print axioms unsafe_return
end
end KiwiLean.P5a.Replay
