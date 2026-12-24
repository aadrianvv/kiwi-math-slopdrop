import KiwiLean.P5e.TilePotential
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Index descendants by their left/right word. The ancestry includes
the root but excludes the leaf itself. -/
namespace KiwiLean.P5e.Spatial.Tile
open Finset
open scoped Classical
noncomputable section

def desc : (n : ℕ) → (Fin n → Bool) → Tile → Tile
  | 0,_,I => I
  | n+1,u,I => desc n (fun i ↦ u i.succ) (I.child (u 0))

def defects (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) : (n : ℕ) → (Fin n → Bool) → Tile → ℕ
  | 0,_,_ => 0
  | n+1,u,I => mark S f δ I + defects S f δ n (fun i ↦ u i.succ) (I.child (u 0))

def cost (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) (h n : ℕ) (I : Tile) (u : Fin n → Bool) :=
  factor δ h ^ defects S f δ n u I * potential S f h (desc n u I)

def many (S : Set ℝ) (f : ℝ → ℝ) (δ α : ℝ) (n : ℕ) (I : Tile) :=
  univ.filter fun u : Fin n → Bool ↦
    (desc n u I).active S ∧ α * (n:ℝ) ≤ defects S f δ n u I

theorem desc_len (n : ℕ) (u : Fin n → Bool) (I : Tile) :
    (desc n u I).len = I.len / 2^n := by
  induction n generalizing I with
  | zero => simp [desc]
  | succ n ih =>
    rw [desc,ih,child_len,pow_succ]
    ring

variable {S : Set ℝ} {f : ℝ → ℝ} {δ α : ℝ} {h : ℕ}

theorem cost_split (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) (h n : ℕ) (I : Tile) :
    ∑ u, cost S f δ h (n+1) I u = factor δ h ^ mark S f δ I *
      ((∑ u, cost S f δ h n (I.child false) u) +
        ∑ u, cost S f δ h n (I.child true) u) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)
  rw [← e.sum_comp (cost S f δ h (n+1) I),Fintype.sum_prod_type,Fintype.sum_bool]
  rw [add_comm,mul_add,mul_sum,mul_sum]
  simp only [e,Fin.consEquiv_apply,cost,defects,desc,Fin.cons_zero,Fin.cons_succ,
    pow_add,mul_assoc]

theorem total_cost (S : Set ℝ) (hf : Short f) (hd : 0 < δ) (hu : δ ≤ 1)
    (hh : 0 < h) (hs : 1/(2:ℝ)^h ≤ δ/4) (n : ℕ) (I : Tile) :
    ∑ u, cost S f δ h n I u ≤ 2^n * potential S f h I := by
  have hp := zero_le_one.trans (factor_gt hd hh).le
  induction n generalizing I with
  | zero => simp [cost,defects,desc]
  | succ n ih =>
    rw [cost_split]
    refine (mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) (pow_nonneg hp _)).trans ?_
    rw [← mul_add,mul_left_comm,pow_succ,mul_assoc ((2:ℝ)^n)]
    exact mul_le_mul_of_nonneg_left (weighted_split S hf hd hu hh hs I) (by positivity)

theorem many_cost (S : Set ℝ) (hf : Short f) (hd : 0 < δ) (hu : δ ≤ 1)
    (hh : 0 < h) (hs : 1/(2:ℝ)^h ≤ δ/4) (α : ℝ) (n : ℕ) (I : Tile) :
    ((many S f δ α n I).card:ℝ) * Real.exp (Real.log (factor δ h) * (α*n)) ≤
      2^n * (2*(h:ℝ)) := by
  have hp := factor_gt hd hh
  have hl := Real.log_pos hp
  let a := Real.exp (Real.log (factor δ h) * (α*n))
  have hi : ∑ _u ∈ many S f δ α n I, a ≤ ∑ u, cost S f δ h n I u := by
    refine le_trans (b := ∑ u ∈ many S f δ α n I, cost S f δ h n I u) ?_ ?_
    · apply sum_le_sum
      intro u hu'
      obtain ⟨ha,hb⟩ := (mem_filter.mp hu').2
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hl.le)
      rw [mul_comm _ ((defects S f δ n u I):ℝ),Real.exp_nat_mul,
        Real.exp_log (zero_lt_one.trans hp)] at he
      exact he.trans (le_mul_of_one_le_right (pow_nonneg (zero_lt_one.trans hp).le _)
        (potential_min hf hh ha))
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ ↦ mul_nonneg (pow_nonneg (zero_lt_one.trans hp).le _)
          (potential_nonneg S hf h _))
  rw [sum_const,nsmul_eq_mul] at hi
  exact hi.trans ((total_cost S hf hd hu hh hs n I).trans
    (mul_le_mul_of_nonneg_left (potential_max S hf h I) (by positivity)))

#print axioms many_cost
end
end KiwiLean.P5e.Spatial.Tile