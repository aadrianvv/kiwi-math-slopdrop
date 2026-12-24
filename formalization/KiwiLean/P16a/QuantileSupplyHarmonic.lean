module

public import KiwiLean.P16a.DenseLowerMoment

/-! A sharper reciprocal-prime estimate from the truncated Euler product. -/
@[expose] public section
namespace KiwiLean.P16a.Quantile
open Finset Filter Real
noncomputable section

private def eulerSum (n : ℕ) (P : Finset ℕ) :=
  ∑ x ∈ supported (Icc 1 n) P, (x:ℝ)⁻¹

private lemma sum_split (n : ℕ) (P : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    eulerSum n (insert p P) ≤ eulerSum n P + (p:ℝ)⁻¹ * eulerSum n (insert p P) := by
  let T := supported (Icc 1 n) (insert p P)
  let A := supported (Icc 1 n) P
  let B := T.image (fun i => p * i)
  have hsub : T ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hi,hf⟩ := mem_supported.mp hx
    by_cases h : p ∈ x.primeFactors
    · obtain ⟨j,rfl⟩ := (Nat.mem_primeFactors.mp h).2.1
      have hj₁ : 0 < j := Nat.pos_of_mul_pos_left (mem_Icc.mp hi).1
      have hj₂ : j ≤ n := (Nat.le_mul_of_pos_left j hp.pos).trans (mem_Icc.mp hi).2
      rw [Nat.primeFactors_mul hp.ne_zero hj₁.ne'] at hf
      exact mem_union_right _ (mem_image.mpr ⟨j,
        mem_supported.mpr ⟨mem_Icc.mpr ⟨hj₁,hj₂⟩,subset_union_right.trans hf⟩,rfl⟩)
    · refine mem_union_left _ (mem_supported.mpr ⟨hi,fun q hq => ?_⟩)
      exact (mem_insert.mp (hf hq)).resolve_left fun he => h (he ▸ hq)
  have hpos (x : ℕ) : 0 ≤ (x:ℝ)⁻¹ := by positivity
  have he : ∑ x ∈ B, (x:ℝ)⁻¹ = (p:ℝ)⁻¹ * eulerSum n (insert p P) := by
    rw [show B = T.image (fun i => p * i) by rfl, sum_image
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    unfold eulerSum T
    simp only [Nat.cast_mul,mul_inv,mul_sum]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hpos x)).trans ?_
  rw [← he]
  exact (le_add_of_nonneg_right (sum_nonneg (s := A ∩ B) (fun x _ => hpos x))).trans_eq
    sum_union_inter

private lemma step (n : ℕ) (P : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    eulerSum n (insert p P) ≤ exp (((p:ℝ)-1)⁻¹) * eulerSum n P := by
  have hpos : 0 ≤ eulerSum n P := sum_nonneg fun _ _ => by positivity
  have h₁ : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₀ : 0 < (p:ℝ) := by linarith
  have hd : 0 < (p:ℝ)-1 := by linarith
  have h : (p:ℝ) / (p-1) ≤ exp (((p:ℝ)-1)⁻¹) := by
    refine le_trans ?_ (add_one_le_exp _)
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hpos)
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  have hs := sum_split n P hp
  field_simp at hs
  linarith

private lemma euler (n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    eulerSum n P ≤ exp (∑ p ∈ P, ((p:ℝ)-1)⁻¹) := by
  induction P using Finset.induction_on with
  | empty =>
    have hsub : supported (Icc 1 n) ∅ ⊆ {1} := by
      intro x hx
      obtain ⟨hi,hf⟩ := mem_supported.mp hx
      by_contra h
      have h' : x ≠ 1 := fun he => h (mem_singleton.mpr he)
      have hx' := (mem_Icc.mp hi).1
      obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd h'
      exact notMem_empty p (hf (Nat.mem_primeFactors.mpr ⟨hp',hd,Nat.ne_of_gt hx'⟩))
    unfold eulerSum
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq ?_
    simp
  | @insert p P h ih =>
    refine (step n P (hp p (mem_insert_self _ _))).trans
      ((mul_le_mul_of_nonneg_left (ih (fun q hq => hp q (mem_insert_of_mem hq))) (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,sum_insert h]

private lemma all_reciprocals (n : ℕ) :
    log ((n:ℝ)+1) ≤ ∑ x ∈ Icc 1 n, (x:ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hh := log_le_sub_one_of_pos
      (by positivity : 0 < ((n:ℝ)+1+1)/(n+1))
    rw [log_div (by positivity) (by positivity), add_div, div_self (by positivity),
      one_div] at hh
    linarith

private lemma telescope (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Icc 2 n, (((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹) = 1 - (n:ℝ)⁻¹ := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.cast_succ, add_sub_cancel_right]
    ring

theorem harmonic_sharp {n : ℕ} (hn : 1 < (n:ℝ)) :
    log (log n) ≤ Dense.harmonic n + 1 := by
  have he : supported (Icc 1 n) (Nat.primesLE n) = Icc 1 n :=
    Subset.antisymm (filter_subset _ _) fun _ hx =>
      mem_supported.mpr ⟨hx,primeFactors_subset Subset.rfl hx⟩
  have hh := euler n (Nat.primesLE n) (fun _ h => Nat.prime_of_mem_primesLE h)
  unfold eulerSum at hh
  rw [he] at hh
  apply (log_le_iff_le_exp (log_pos hn)).mpr
  refine (log_le_log (by linarith : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ n+1)).trans
    ((all_reciprocals n).trans (hh.trans (exp_le_exp.mpr ?_)))
  have hsub : Nat.primesLE n ⊆ Icc 2 n := fun p hp =>
    mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp,Nat.le_of_mem_primesLE hp⟩
  have ht : ∑ p ∈ Nat.primesLE n, (((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹) ≤
      ∑ p ∈ Icc 2 n, (((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹) := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => sub_nonneg.mpr ?_
    have hh : 2 ≤ (p:ℝ) := by exact_mod_cast (mem_Icc.mp hp).1
    exact inv_anti₀ (by linarith) (by linarith)
  have hn' : 1 < n := by exact_mod_cast hn
  rw [sum_sub_distrib,telescope n hn'.le] at ht
  unfold Dense.harmonic
  linarith only [ht, (by positivity : 0 ≤ (n:ℝ)⁻¹)]

end
end KiwiLean.P16a.Quantile
