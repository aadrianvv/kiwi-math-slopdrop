module

public import KiwiLean.Wave36_4Support.Wave36_4Lengths
public import KiwiLean.Wave36_4Support.Wave36_4Secants
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

open scoped BigOperators Topology
open Filter
namespace KiwiLean.Wave36_4

theorem insertMinimum_bijective (n : ℕ) :
    Function.Bijective (fun p : Fin (n+1) × Equiv.Perm (Fin n) => insertMinimum p.1 p.2) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨k,s⟩ ⟨l,t⟩ H
    change insertMinimum k s = insertMinimum l t at H
    have Hk : k = l := by
      apply (insertMinimum l t).injective
      rw [← H,insertMinimum_at,H,insertMinimum_at]
    subst l
    congr 1
    apply Equiv.ext
    intro i
    have Hi := congrArg (fun u : Equiv.Perm (Fin (n+1)) => u (k.succAbove i)) H
    rw [insertMinimum_old,insertMinimum_old] at Hi
    exact Fin.succ_injective _ Hi
  · simp [Fintype.card_perm,Nat.factorial_succ]

noncomputable def insertionEquivalence (n : ℕ) :
    (Fin (n+1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective _ (insertMinimum_bijective n)

noncomputable def expectedLengthLIS (n : ℕ) : ℝ :=
  (∑ s : Equiv.Perm (Fin n), (lengthLIS s : ℝ))/(n.factorial:ℝ)

noncomputable def expectedRightmost (n : ℕ) [NeZero n] : ℝ :=
  (∑ s : Equiv.Perm (Fin n), ((rightmost s).val+1 : ℝ))/(n.factorial:ℝ)

theorem one_for_each_eligible_slot {n : ℕ} (r : Fin n) :
    (∑ k : Fin (n+1), (if k ≤ r.castSucc then (1:ℝ) else 0)) = (r.val+1:ℝ) := by
  classical
  rw [← Finset.sum_filter]
  have HE : (Finset.univ.filter (fun k : Fin (n+1) => k ≤ r.castSucc)) =
      Finset.Iic r.castSucc := by ext k; simp
  rw [HE]
  simp

/-- Exact insertion expectation for the literal uniform permutation
space. The rank on the right is one-based. -/
theorem insertion_expectation (n : ℕ) [NeZero n] :
    ((n:ℝ)+1)*(expectedLengthLIS (n+1)-expectedLengthLIS n) = expectedRightmost n := by
  classical
  have H := (Fintype.sum_equiv (insertionEquivalence n)
    (fun p : Fin (n+1) × Equiv.Perm (Fin n) => (lengthLIS (insertMinimum p.1 p.2):ℝ))
    (fun s : Equiv.Perm (Fin (n+1)) => (lengthLIS s:ℝ)) (fun _ => rfl)).symm
  rw [Fintype.sum_prod_type,Finset.sum_comm] at H
  simp_rw [lengthLIS_insert_minimum,Nat.cast_add] at H
  have HI (s : Equiv.Perm (Fin n)) :
      (∑ k : Fin (n+1), (((if k ≤ (rightmost s).castSucc then (1:ℕ) else 0):ℕ):ℝ)) =
        ((rightmost s).val+1:ℝ) := by
    simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using one_for_each_eligible_slot (rightmost s)
  have HJ (s : Equiv.Perm (Fin n)) :
      (∑ k : Fin (n+1), ((lengthLIS s : ℝ) +
        (((if k ≤ (rightmost s).castSucc then (1:ℕ) else 0):ℕ):ℝ))) =
        ((n:ℝ)+1)*(lengthLIS s:ℝ)+((rightmost s).val+1:ℝ) := by
    rw [Finset.sum_add_distrib,HI,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_succ]
  simp_rw [HJ] at H
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at H
  unfold expectedLengthLIS expectedRightmost
  rw [H,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hF : (n.factorial:ℝ) ≠ 0 := by positivity
  have hN : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hF,hN]
  ring


noncomputable def expectedRightmostTotal (n : ℕ) : ℝ :=
  if h : n ≠ 0 then @expectedRightmost n ⟨h⟩ else 0

/-- Concavity of the mean LIS length together with the classical
2 sqrt(n) asymptotic yields mean rightmost first rank asymptotic sqrt(n).
Both of the standard prior facts are explicit and separate. -/
theorem expectedRightmost_normalized_tendsto
    (hc : Antitone (fun n => expectedLengthLIS (n+1)-expectedLengthLIS n))
    (hf : Filter.Tendsto (fun n => expectedLengthLIS n/Real.sqrt n)
      Filter.atTop (𝓝 2)) :
    Filter.Tendsto (fun n => expectedRightmostTotal n/Real.sqrt n)
      Filter.atTop (𝓝 1) := by

  have H := limit_scaled_increment expectedLengthLIS hc hf
  have hInv : Filter.Tendsto (fun n : ℕ => (n:ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hA := (tendsto_const_nhds (x := (1:ℝ))).add hInv
  rw [add_zero] at hA
  have hProd := hA.mul H
  rw [one_mul] at hProd
  apply hProd.congr'
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  have hS := insertion_expectation n
  have hNp : (0:ℝ) < n := by exact_mod_cast hn
  have hh : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNp).ne'
  simp only [expectedRightmostTotal,dite_eq_left hn.ne']
  rw [← hS]
  field_simp [hh,hNp.ne']
  have HS := Real.sq_sqrt hNp.le
  ring_nf
  simp [HS,mul_comm]

#print axioms insertion_expectation
#print axioms expectedRightmost_normalized_tendsto
end KiwiLean.Wave36_4
