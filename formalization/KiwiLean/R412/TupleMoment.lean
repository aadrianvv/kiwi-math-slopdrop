import KiwiLean.R412.TupleWeight

/-!
# R412 §7: exact weighted bin moments

A relation records pairs in the same bin for the fixed assignment; it may
be empty for an unassigned point. Expanding one more weighted choice
than the power of the anchored load simultaneously controls every bin,
without any dependence on the number of bins.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Tuples
open PrivateGrid

variable {X Ω : Type*} [Fintype X] {n : ℕ} (w : X → ℝ) (R : Ω → X → X → Prop)

/-- Total weight of the points in the same active bin as x. -/
def bucket (σ : Ω) (x : X) := ∑ y, if R σ x y then w y else 0

def moment (n : ℕ) (σ : Ω) := ∑ x, w x * (bucket w R σ x)^n

def Clustered : Prop := ∀ σ x y z, R σ x y → R σ x z → R σ y z

theorem bucket_nonneg (hw : ∀ x, 0 ≤ w x) (σ : Ω) (x : X) : 0 ≤ bucket w R σ x := by
  refine sum_nonneg ?_
  intro y _
  split
  · exact hw _
  · exact le_rfl

theorem bucket_power (hw : ∀ x, 0 ≤ w x) (hr : Clustered R)
    (n : ℕ) (σ : Ω) (x : X) : (bucket w R σ x)^(n+1) ≤ moment w R n σ := by
  rw [pow_succ']
  conv_lhs =>
    lhs
    unfold bucket
  rw [sum_mul]
  refine sum_le_sum ?_
  intro y _
  split
  · next hy =>
    have hle : bucket w R σ x ≤ bucket w R σ y := by
      refine sum_le_sum ?_
      intro z _
      split
      · next hz => rw [ite_eq_left (hr _ _ _ _ hy hz)]
      · split
        · exact hw _
        · exact le_rfl
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bucket_nonneg w R hw _ _) hle _) (hw y)
  · rw [zero_mul]
    exact mul_nonneg (hw y) (pow_nonneg (bucket_nonneg w R hw _ _) _)

theorem bucket_expansion (σ : Ω) (x : X) (n : ℕ) :
    (bucket w R σ x)^n =
      ∑ v : Fin n → X, if ∀ i, R σ x (v i) then ∏ i, w (v i) else 0 := by
  have hh := Fintype.prod_sum (κ := fun _ : Fin n => X)
    (fun _ y => if R σ x y then w y else 0)
  rw [prod_const,card_univ,Fintype.card_fin] at hh
  refine hh.trans (sum_congr rfl ?_)
  intro v _
  rw [Fintype.prod_ite_zero]
  split <;> simp_all only

variable [Fintype Ω]

theorem bucket_total (x : X) (n : ℕ) :
    ∑ σ, (bucket w R σ x)^n =
      ∑ v : Fin n → X, (∏ i, w (v i)) * mass (fun σ => ∀ i, R σ x (v i)) := by
  simp_rw [bucket_expansion]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  unfold mass
  congr 4

variable (F : Finset X → X → ℝ)

/-- The input from the private-coefficient argument at tuple length n+1. -/
def TupleBound (n : ℕ) : Prop :=
  ∀ x (v : Fin n → X), mass (fun σ => ∀ i, R σ x (v i)) ≤
    (Fintype.card Ω : ℝ) * ∏ i, F (history {x} v i) (v i)

theorem bucket_average {K : ℝ} (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x)
    (hF : ∀ S x, 0 ≤ F S x) (hg : Growth w F n K)
    (ht : TupleBound R F n) (x : X) :
    ∑ σ, (bucket w R σ x)^n ≤ (Fintype.card Ω : ℝ) * K^n := by
  rw [bucket_total]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (tail_bound (n := n) w F hK hw hF hg {x} (singleton_nonempty _) (by simp [Nat.add_comm]))
    (Nat.cast_nonneg (Fintype.card Ω)))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro v _
  rw [term,prod_mul_distrib,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ht x v) (prod_nonneg fun _ _ => hw _)

theorem moment_average {K : ℝ} (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x)
    (hF : ∀ S x, 0 ≤ F S x) (hg : Growth w F n K)
    (ht : TupleBound R F n) :
    ∑ σ, moment w R n σ ≤ (Fintype.card Ω : ℝ) * (∑ x, w x) * K^n := by
  unfold moment
  rw [sum_comm,mul_comm (Fintype.card Ω:ℝ),mul_assoc,sum_mul]
  refine sum_le_sum ?_
  intro x _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (bucket_average w R F hK hw hF hg ht x) (hw _)

end KiwiLean.R412.Tuples
