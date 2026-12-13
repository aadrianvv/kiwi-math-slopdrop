import KiwiLean.P5a.RecordBuild

/-! Transfer from the expected packed optimum to the expected
certified optimum. One price for the whole word costs 2N exp(-K);
local prices cost at most 5^m δ^r for r exceptional completed levels. -/
namespace KiwiLean.P5a.Replay
open Finset Real
open scoped Classical
noncomputable section

def Global (K : ℕ) (w : Word) : Prop :=
  ∀ i < w.length, Safe (K:ℝ) (w.take i).reverse

def Certified (b K m : ℕ) (A : ℝ) (w : Word) (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  Row b K A 0 0 w S f ∧ S.card ≤ m*b ∧ ∀ i ∈ S, Safe (K:ℝ) (w.take i).reverse

def value (b K m : ℕ) (A : ℝ) (w : Word) : ℕ :=
  sSup {n | ∃ S f, Certified b K m A w S f ∧ S.card = n}

variable {b K B m n r : ℕ} {A δ : ℝ} {w : Word} {u : List ℤ}

theorem attain (b K m : ℕ) (A : ℝ) (w : Word) :
    ∃ S f, Certified b K m A w S f ∧ S.card = value b K m A w := by
  let Z := {n | ∃ S f, Certified b K m A w S f ∧ S.card = n}
  have hn : Z.Nonempty := ⟨0,∅,_,⟨row_nil _ _ _ _ _ _,by simp,by simp⟩,rfl⟩
  have hb : BddAbove Z := by
    refine ⟨m*b,?_⟩
    rintro n ⟨_,_,h,rfl⟩
    exact h.2.1
  exact Nat.sSup_mem hn hb

theorem le_value {S : Finset ℕ} {f : ℕ → ℕ} (h : Certified b K m A w S f) :
    S.card ≤ value b K m A w := by
  unfold value
  refine le_csSup ?_ ⟨_,_,h,rfl⟩
  refine ⟨m*b,?_⟩
  rintro n ⟨_,_,hh,rfl⟩
  exact hh.2.1

theorem global_budget (n K : ℕ) :
    prob n (fun w ↦ ¬ Global K w) ≤ n * (2*exp (-(K:ℝ))) := by
  let S (i : ℕ) (w : Word) := ¬ Safe (K:ℝ) (w.take i).reverse
  have h (i : ℕ) (hi : i ∈ range n) : prob n (S i) ≤ 2*exp (-(K:ℝ)) := by
    have hh := prob_take (mem_range.mp hi).le (fun w ↦ ¬ Safe (K:ℝ) w.reverse)
    change prob n (S i) = _ at hh
    rw [hh]
    exact (av_reverse i (fun w ↦ bit (¬ Safe (K:ℝ) w))).le.trans (unsafe_bound i K)
  calc
    _ ≤ av n (fun w ↦ ∑ i ∈ range n, bit (S i w)) := by
      apply av_le
      intro w hw
      by_cases hg : Global K w
      · rw [bit_no (not_not.mpr hg)]
        exact sum_nonneg fun _ _ ↦ bit_nonneg _
      rw [bit_yes hg]
      unfold Global at hg
      push Not at hg
      obtain ⟨i,hi,hu⟩ := hg
      have hh : S i w := hu
      refine le_trans (bit_yes hh).ge (single_le_sum (f := fun i ↦ bit (S i w))
        (fun _ _ ↦ bit_nonneg _) (mem_range.mpr (by omega)))
    _ ≤ _ := by
      rw [av_sum n _ (fun i w ↦ bit (S i w))]
      exact (sum_le_sum h).trans_eq (by simp)

theorem replay_pay (hb : 0 < b) (hu : Request B m 0 0 w u) (hs : u.length ≤ B*m)
    (K r : ℕ) (A : ℝ) :
    (b:ℝ)*u.length ≤ m*((b:ℝ)*b) + r*((b:ℝ)*B) +
      (8*(B:ℝ))*(value b K m A w:ℝ) + ((b:ℝ)*B*m) *
      (bit (¬Global K w) + bit (Costly b K A m 0 0 r w)) := by
  by_cases hh : Global K w ∧ ¬Costly b K A m 0 0 r w
  · obtain ⟨S,f,hS,hsize,hval⟩ := replay hb hu hh.2
    have hv := le_value (b := b) (K := K) (m := m) (A := A) (w := w) (S := S) (f := f)
      ⟨hS,hsize,fun i hi ↦ hh.1 i (hS.good i hi).1⟩
    rw [bit_no (not_not.mpr hh.1),bit_no hh.2,add_zero,mul_zero,add_zero,mul_comm (8*(B:ℝ))]
    exact_mod_cast hval.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _)
  · have he : 1 ≤ bit (¬Global K w) + bit (Costly b K A m 0 0 r w) := by
      by_cases hg : Global K w
      · have hc : Costly b K A m 0 0 r w := Classical.byContradiction fun hn ↦ hh ⟨hg,hn⟩
        rw [bit_yes hc]; exact le_add_of_nonneg_left (bit_nonneg _)
      · rw [bit_yes hg]; exact le_add_of_nonneg_right (bit_nonneg _)
    have hu' : (b:ℝ)*u.length ≤ (b:ℝ)*B*m := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)
    exact le_add_of_nonneg_of_le (by positivity) (hu'.trans (le_mul_of_one_le_right
      (by positivity) he))

theorem replay_average (hb : 0 < b) (hδ : 0 ≤ δ) (hu : δ ≤ 1) (hl : loss b K A ≤ δ)
    (r : ℕ) {F : Word → ℕ} (hf : ∀ w : Word, w.length = n →
      ∃ u, Request B m 0 0 w u ∧ u.length ≤ B*m ∧ u.length = F w) :
    (b:ℝ)*av n (fun w ↦ (F w:ℝ)) ≤ m*((b:ℝ)*b) + r*((b:ℝ)*B) +
      (8*(B:ℝ))*av n (fun w ↦ (value b K m A w:ℝ)) + ((b:ℝ)*B*m) *
      ((n:ℝ)*(2*exp (-(K:ℝ))) + 5^m*δ^r) := by
  let a := (m:ℝ)*(b*b:ℝ) + r*(b*B:ℝ)
  let Y (w : Word) := bit (¬Global K w) + bit (Costly b K A m 0 0 r w)
  have hh : av n (fun w ↦ (b:ℝ)*F w) ≤
      av n (fun w ↦ a + 8*(B:ℝ)*(value b K m A w:ℝ) + ((b:ℝ)*B*m)*Y w) := by
    apply av_le
    intro w hw
    obtain ⟨u,h,S,h'⟩ := hf w hw
    rw [← h']
    exact replay_pay hb h S K r A
  rw [av_mul,av_add,av_add,av_const,av_mul,av_mul] at hh
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  unfold Y
  rw [av_add]
  exact add_le_add (global_budget n K) (costly_prob hb hδ hu hl m n r 0 0)

#print axioms replay_average
end
end KiwiLean.P5a.Replay
