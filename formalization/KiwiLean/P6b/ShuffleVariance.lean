import KiwiLean.P6b.ShuffleProbability

/-! A Chebyshev bound for an arbitrary set of prefix slots. -/
namespace KiwiLean.P6b.TwoPart
open Finset
noncomputable section

variable {V : Type} [DecidableEq V]

open Classical in
theorem shuffle_variance {A C : Finset V} (hC : C ⊆ A)
    {j : ℕ} (hj : 2 ≤ j) (hn : j ≤ A.card) :
    let μ := (C.card:ℝ)*(j:ℝ)/A.card
    (∑ S ∈ A.powersetCard j, (((C ∩ S).card:ℝ)-μ)^2) ≤
      ((A.card.choose j:ℕ):ℝ) * (C.card:ℝ) / 4 := by
  classical
  intro μ
  let s := A.powersetCard j
  let n : ℕ := A.card
  let k : ℕ := C.card
  let l (S : Finset V) : ℝ := (C ∩ S).card
  let w : ℝ := n.choose j
  let p : ℝ := (j:ℝ)/n
  let q : ℝ := (j:ℝ)*(j-1)/((n:ℝ)*(n-1))
  have hj' : 0 < j := by omega
  have hn' : 1 < n := by omega
  have hnR : 1 < (n:ℝ) := by exact_mod_cast hn'
  have hw : 0 < w := by unfold w; exact_mod_cast Nat.choose_pos hn
  have hm : μ = k*p := by unfold μ p k n; ring
  have hcard : (s.card:ℝ) = w := by simp [s,w,n]
  have hfirst : (∑ S ∈ s, l S) = (k:ℝ)*w*p := by
    have H := congrArg (fun a : ℕ ↦ (a:ℝ)) (shuffle_first_count hC hj')
    push_cast at H
    calc
      _ = (k:ℝ)*((n-1).choose (j-1):ℝ) := H
      _ = _ := by
        have h := single_probability hj' hn
        change ((n-1).choose (j-1):ℝ)/w = p at h
        rw [(div_eq_iff hw.ne').mp h]
        ring
  have hsecond : (∑ S ∈ s, l S * (l S-1)) = (k:ℝ)*((k:ℝ)-1)*w*q := by
    have H := congrArg (fun v : ℕ ↦ (v:ℝ)) (shuffle_second_count hC hj)
    rw [Nat.cast_sum,Nat.cast_mul] at H
    change (∑ S ∈ s, (((C ∩ S).card*((C ∩ S).card-1):ℕ):ℝ)) =
      (((k*(k-1)):ℕ):ℝ) * ((n-2).choose (j-2):ℕ) at H
    calc
      _ = (∑ S ∈ s, (((C ∩ S).card*((C ∩ S).card-1):ℕ):ℝ)) := by
        apply sum_congr rfl
        intro S _
        by_cases h : 0 < (C ∩ S).card
        · simp only [Nat.cast_mul,Nat.cast_sub (Nat.succ_le_of_lt h),Nat.cast_one,l]
        · have hz : (C ∩ S).card = 0 := by omega
          simp [l,hz]
      _ = _ := by
        rw [H]
        have h := pair_probability hj hn
        change ((n-2).choose (j-2):ℝ)/w = q at h
        rw [(div_eq_iff hw.ne').mp h]
        by_cases hk : 0 < k
        · rw [Nat.cast_mul,Nat.cast_sub (Nat.succ_le_of_lt hk),Nat.cast_one]
          ring
        · have hk' : k = 0 := by omega
          simp [hk']
  have hpq : q ≤ p^2 := by
    have hnj : (j:ℝ) ≤ n := by exact_mod_cast hn
    have hN : 0 < (n:ℝ) := by linarith
    have hjR : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    have hN' : 0 < (n:ℝ)-1 := by linarith
    unfold q p
    have h : ((j:ℝ)-1)/((n:ℝ)-1) ≤ (j:ℝ)/n := by
      rw [div_le_div_iff₀ hN' hN]
      nlinarith
    simpa only [← mul_div_mul_comm, pow_two] using
      (mul_le_mul_of_nonneg_left h (div_nonneg hjR hN.le))
  have hsum : (∑ S ∈ s, (l S-μ)^2) =
      (k:ℝ)*((k:ℝ)-1)*w*q + (k:ℝ)*w*p - w*((k:ℝ)*p)^2 := by
    calc
      _ = ∑ S ∈ s, (l S*(l S-1)+l S-2*μ*l S+μ^2) := by
        apply sum_congr rfl
        intro S _
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,
          sum_const,nsmul_eq_mul,hcard,hfirst,hsecond,hm]
        ring
  change (∑ S ∈ s, (l S-μ)^2) ≤ w*k/4
  rw [hsum]
  by_cases hk : k = 0
  · simp [hk]
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hq := mul_le_mul_of_nonneg_left hpq
      (show 0 ≤ (k:ℝ)*((k:ℝ)-1)*w by positivity)
    have hh := mul_nonneg (show 0 ≤ w*(k:ℝ) by positivity) (sq_nonneg (p-1/2))
    nlinarith only [hq,hh]

open Classical in
theorem shuffle_chebyshev {A C : Finset V} (hC : C ⊆ A)
    {j : ℕ} (hj : 2 ≤ j) (hn : j ≤ A.card)
    {δ : ℝ} (hδ : 0 < δ) :
    let μ := (C.card:ℝ)*(j:ℝ)/A.card
    ((A.powersetCard j).filter
      (fun S ↦ δ ≤ |((C ∩ S).card:ℝ)-μ|)).card / (A.card.choose j:ℝ)
        ≤ (C.card:ℝ)/(4*δ^2) := by
  classical
  intro μ
  let Ω := A.powersetCard j
  let f (S : Finset V) := (((C ∩ S).card:ℝ)-μ)^2
  let B := Ω.filter (fun S ↦ δ ≤ |((C ∩ S).card:ℝ)-μ|)
  have hB : B ⊆ Ω := filter_subset ..
  have hδ' : 0 < δ^2 := sq_pos_of_pos hδ
  have hw : (0:ℝ) < A.card.choose j := by exact_mod_cast Nat.choose_pos hn
  have hsum : (B.card:ℝ)*δ^2 ≤ (A.card.choose j:ℝ)*(C.card:ℝ)/4 := by
    calc
      _ = ∑ _ ∈ B, δ^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ S ∈ B, f S := by
        apply sum_le_sum
        intro S h
        have h' := (mem_filter.mp h).2
        unfold f
        rw [← sq_abs (((C ∩ S).card:ℝ)-μ)]
        exact pow_le_pow_left₀ hδ.le h' _
      _ ≤ ∑ S ∈ Ω, f S :=
        sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ _ := shuffle_variance hC hj hn
  rw [div_le_div_iff₀ hw (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hsum (show (0:ℝ) ≤ 4 by norm_num)]

#print axioms shuffle_chebyshev
#print axioms shuffle_variance
end
end KiwiLean.P6b.TwoPart
