import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.Infix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Fair chronological words, with elementary stopping by prefix-free languages.
No infinite stopping rule, return-time distribution or tail conditioning is used. -/
namespace KiwiLean.P5a.Replay
open Finset
open scoped Classical
noncomputable section

abbrev Word := List Bool

def av : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (av n (fun v ↦ f (false :: v)) + av n (fun v ↦ f (true :: v)))/2

theorem av_succ (n : ℕ) (f : Word → ℝ) :
    av (n+1) f = (av n (fun v ↦ f (false :: v)) + av n (fun v ↦ f (true :: v)))/2 := by
  rw [av]

def bit (p : Prop) : ℝ := if p then 1 else 0
def prob (n : ℕ) (S : Word → Prop) : ℝ := av n (fun w ↦ bit (S w))

variable {n : ℕ} {S T : Word → Prop} {f g : Word → ℝ}

@[simp] theorem bit_yes {p : Prop} (hp : p) : bit p = 1 := ite_eq_left hp
@[simp] theorem bit_no {p : Prop} (hp : ¬p) : bit p = 0 := ite_eq_right hp
theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num

theorem av_const (n : ℕ) (c : ℝ) : av n (fun _ ↦ c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [av,ih]; ring

theorem av_add (n : ℕ) (f g : Word → ℝ) :
    av n (fun w ↦ f w + g w) = av n f + av n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [av, av_succ n f, av_succ n g,
      ih (fun w ↦ f (false :: w)) (fun w ↦ g (false :: w)),
      ih (fun w ↦ f (true :: w)) (fun w ↦ g (true :: w))]
    ring

theorem av_mul (n : ℕ) (c : ℝ) (f : Word → ℝ) :
    av n (fun w ↦ c * f w) = c * av n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [av,av_succ n f,ih,ih]
    ring

theorem av_le (h : ∀ w, w.length = n → f w ≤ g w) : av n f ≤ av n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [av,av]
    exact div_le_div_of_nonneg_right (add_le_add
      (ih fun v hv ↦ h (false :: v) (by simp [hv]))
      (ih fun v hv ↦ h (true :: v) (by simp [hv]))) (by norm_num)

theorem av_congr (h : ∀ w, w.length = n → f w = g w) : av n f = av n g :=
  le_antisymm (av_le fun w hw ↦ (h w hw).le) (av_le fun w hw ↦ (h w hw).ge)

theorem av_sum {ι : Type*} (n : ℕ) (A : Finset ι) (f : ι → Word → ℝ) :
    av n (fun w ↦ ∑ i ∈ A, f i w) = ∑ i ∈ A, av n (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [av_const]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [av_add,ih]

theorem av_snoc (n : ℕ) (f : Word → ℝ) :
    av (n+1) f = (av n (fun w ↦ f (w ++ [false])) + av n (fun w ↦ f (w ++ [true])))/2 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [av,ih (fun w ↦ f (false :: w)),ih (fun w ↦ f (true :: w)),
      av_succ n,av_succ n]
    simp only [List.cons_append]
    ring

theorem av_reverse (n : ℕ) (f : Word → ℝ) :
    av n (fun w ↦ f w.reverse) = av n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [av,av_snoc n f]
    simp only [List.reverse_cons]
    rw [ih (fun w ↦ f (w ++ [false])),ih (fun w ↦ f (w ++ [true]))]

theorem prob_nonneg (n : ℕ) (S : Word → Prop) : 0 ≤ prob n S := by
  exact (av_const n 0).ge.trans (av_le fun _ _ ↦ bit_nonneg _)

theorem prob_le (n : ℕ) (S : Word → Prop) : prob n S ≤ 1 :=
  (av_le (f := fun w ↦ bit (S w)) (g := fun _ ↦ (1:ℝ)) (n := n)
    (fun _ _ ↦ bit_le _)).trans_eq (av_const _ _)

theorem prob_mono (h : ∀ w, w.length = n → S w → T w) : prob n S ≤ prob n T := by
  apply av_le
  intro w hw
  by_cases hs : S w
  · rw [bit_yes hs,bit_yes (h w hw hs)]
  · rw [bit_no hs]; exact bit_nonneg _

theorem prob_union (n : ℕ) (S T : Word → Prop) :
    prob n (fun w ↦ S w ∨ T w) ≤ prob n S + prob n T := by
  unfold prob
  rw [← av_add]
  apply av_le
  intro w _
  by_cases hs : S w
  · rw [bit_yes (Or.inl hs : S w ∨ T w),bit_yes hs]; exact le_add_of_nonneg_right (bit_nonneg _)
  · simp [hs]

theorem prob_step (n : ℕ) (S : Word → Prop) :
    prob (n+1) S = (prob n (fun w ↦ S (false :: w)) + prob n (fun w ↦ S (true :: w)))/2 := by
  unfold prob; rw [av]

def Free (S : Word → Prop) : Prop := ∀ p u : Word, S p → S (p ++ u) → u = []
def thenTest (S T : Word → Prop) (w : Word) : Prop :=
  ∃ p t : Word, p ++ t = w ∧ S p ∧ T t
def hits (S : Word → Prop) := thenTest S (fun _ ↦ True)

theorem Free.cons (h : Free S) (b : Bool) : Free (fun w ↦ S (b :: w)) :=
  fun p u ↦ h (b :: p) u

theorem then_nil (hs : S []) (hf : Free S) (T : Word → Prop) :
    thenTest S T = T := by
  funext w
  apply propext
  constructor
  · rintro ⟨p,t,rfl,hp,ht⟩
    have he : p = [] := hf [] p hs hp
    subst p
    exact ht
  · exact fun ht ↦ ⟨[],w,rfl,hs,ht⟩

theorem then_cons (hs : ¬ S []) (T : Word → Prop) (b : Bool) :
    (fun w ↦ thenTest S T (b :: w)) = thenTest (fun w ↦ S (b :: w)) T := by
  funext w
  apply propext
  constructor
  · rintro ⟨p,t,he,hp,ht⟩
    cases p with
    | nil => exact (hs hp).elim
    | cons c p =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact ⟨p,t,rfl,hp,ht⟩
  · rintro ⟨p,t,rfl,hp,ht⟩
    exact ⟨b :: p,t,rfl,hp,ht⟩

theorem then_empty (hs : ¬ S []) (T : Word → Prop) : prob 0 (thenTest S T) = 0 := by
  change bit (thenTest S T []) = _
  apply bit_no
  rintro ⟨p,t,he,hp,_⟩
  exact hs ((List.append_eq_nil_iff.mp he).1 ▸ hp)

theorem then_prob (hf : Free S) {c : ℝ} (ht : ∀ m ≤ n, prob m T ≤ c) :
    prob n (thenTest S T) ≤ prob n (hits S) * c := by
  unfold hits
  induction n generalizing S with
  | zero =>
    by_cases hs : S []
    · rw [then_nil hs hf,then_nil hs hf]
      simpa [prob,av] using ht 0 le_rfl
    · rw [then_empty hs,then_empty hs,zero_mul]
  | succ n ih =>
    by_cases hs : S []
    · rw [then_nil hs hf,then_nil hs hf]
      have h : prob (n+1) (fun _ ↦ True) = 1 := by simp [prob,av_const]
      rw [h,one_mul]
      exact ht _ le_rfl
    have ht' : ∀ m ≤ n, prob m T ≤ c := fun m hm ↦ ht _ (Nat.le_succ_of_le hm)
    rw [prob_step,prob_step (S := thenTest S (fun _ ↦ True)),then_cons hs,
      then_cons hs,then_cons hs,then_cons hs]
    linarith only [ih (hf.cons false) ht',ih (hf.cons true) ht']

#print axioms then_prob
end
end KiwiLean.P5a.Replay
