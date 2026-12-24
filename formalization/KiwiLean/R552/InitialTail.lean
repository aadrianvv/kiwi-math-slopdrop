import KiwiLean.R552.InitialDelta
import Mathlib.Tactic.Ring

/-!
# A stable weighted binomial tail

`Tail D g K` witnesses that g is a linear combination of nonconstant
basis functions with weighted coefficient sum at most K, weight 2^j at j.
The transform costs at most 4D in this norm, and its successive
differences are bounded by twice the original norm.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.Initial

variable {D j r : ℕ} {K : ℝ} {g : ℕ → ℝ}

inductive Tail (D : ℕ) : (ℕ → ℝ) → ℝ → Prop
  | empty : Tail D (fun _ => 0) 0
  | atom (j : ℕ) (hj : 0 < j) (hd : j ≤ D) : Tail D (b D j) (2^j)
  | add {g h : ℕ → ℝ} {K L : ℝ} : Tail D g K → Tail D h L → Tail D (fun r => g r + h r) (K+L)
  | scale {g : ℕ → ℝ} {K : ℝ} (c : ℝ) : Tail D g K → Tail D (fun r => c*g r) (|c| * K)
  | mono {g : ℕ → ℝ} {K L : ℝ} : Tail D g K → K ≤ L → Tail D g L

lemma Tail.at_zero (hg : Tail D g K) : g 0 = 0 := by
  induction hg with
  | empty => rfl
  | atom j hj _ => cases j <;> simp_all
  | add _ _ h₁ h₂ => simp [h₁,h₂]
  | scale _ _ h => simp [h]
  | mono _ _ h => exact h

lemma Tail.strand_bound (hj : j ≤ D) : Tail D (strand D j) (2*(2^j-1)) := by
  induction j with
  | zero =>
    simpa [show strand D 0 = fun _ => 0 by ext r; simp [strand]] using (empty (D := D))
  | succ j ih =>
    rw [show strand D (j+1) = fun r => strand D j r + b D (j+1) r from funext (strand_succ D j)]
    exact ((ih (by omega)).add (atom (j+1) (by omega) hj)).mono (by rw [pow_succ]; linarith)

lemma Tail.image_bound (hj : j ≤ D) :
    Tail D (tailImage D j) (4*D*(2:ℝ)^j) := by
  have ha := (strand_bound hj).scale (D:ℝ)
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at ha
  have hb : Tail D (fun r => ((D:ℝ)-j)*b D (j+1) r) (D * (2:ℝ)^(j+1)) := by
    rcases hj.eq_or_lt with he|hl
    · subst j
      simp only [sub_self,zero_mul]
      exact empty.mono (by positivity)
    · have hh := (atom (j+1) (by omega) hl).scale ((D:ℝ)-j)
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hl.le : (j:ℝ) ≤ D))] at hh
      exact hh.mono (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (by positivity))
  exact (ha.add hb).mono (by rw [pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) D])

lemma Tail.transfer (hg : Tail D g K) :
    ∃ v, Divided D g v ∧ Tail D v (4*D*K) ∧ ∀ r < D, |v (r+1)-v r| ≤ 2*K := by
  induction hg with
  | empty =>
    exact ⟨fun _ => 0,fun _ _ => by ring,by rw [mul_zero]; exact empty,fun _ _ => by simp⟩
  | atom j _ hj =>
    exact ⟨tailImage D j,tailImage_divided hj,image_bound hj,fun _ => tailImage_delta hj⟩
  | @add g h K L _ _ ig ih =>
    obtain ⟨v,hv,ht,hb⟩ := ig
    obtain ⟨w,hw,hu,hc⟩ := ih
    refine ⟨_,hv.add hw,by rw [mul_add]; exact ht.add hu,?_⟩
    intro r hr
    rw [add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hb r hr) (hc r hr))
  | @scale g K c _ ig =>
    obtain ⟨v,hv,ht,hb⟩ := ig
    refine ⟨_,hv.scale c,(ht.scale c).mono (by exact le_of_eq (by ring)),?_⟩
    intro r hr
    rw [← mul_sub,abs_mul,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (hb r hr) (abs_nonneg _)
  | @mono g K L _ hl ig =>
    obtain ⟨v,hv,ht,hb⟩ := ig
    exact ⟨_,hv,ht.mono (mul_le_mul_of_nonneg_left hl (by positivity)),
      fun r hr => (hb r hr).trans (mul_le_mul_of_nonneg_left hl (by norm_num))⟩

#print axioms Tail.transfer
end KiwiLean.R552.Initial
