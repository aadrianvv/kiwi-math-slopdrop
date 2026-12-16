import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum

/-! A finite dyadic summation lemma for cumulative spatial counts.
The output retains the sharp power b-a when a<b. -/

namespace KiwiLean.R404

open Set Real
open scoped BigOperators Classical
noncomputable section

def dyadicCountConstant (a b : ℝ) : ℝ := (2:ℝ)^b * ((2:ℝ)^(b-a)/((2:ℝ)^(b-a)-1))

theorem dyadicCountConstant_pos {a b : ℝ} (hab : a<b) : 0<dyadicCountConstant a b := by
  have e := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (sub_pos.mpr hab)
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (div_pos (zero_lt_one.trans e) (sub_pos.mpr e))

theorem dyadic_weight_sum {α : Type*} (A : Finset α) (d : α → ℝ)
    {a b C R : ℝ} (ha : 0≤a) (hab : a<b) (hC : 0≤C) (hR : 1≤R)
    (bounds : ∀ x∈A, 1≤d x ∧ d x≤R)
    (count : ∀ L : ℝ, 1≤L → L≤2*R → ((A.filter fun x => d x<L).card:ℝ)≤C*L^b) :
    (∑ x∈A, (d x)^(-a)) ≤ C*dyadicCountConstant a b * R^(b-a) := by
  let N := ⌊R⌋₊
  let J := Nat.log2 N
  let bin (x : α) := Nat.log2 ⌊d x⌋₊
  let T (j : ℕ) := (2:ℝ)^j
  let q := (2:ℝ)^(b-a)
  have q1 : 1<q := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hab)
  have R0 : 0≤R := zero_le_one.trans hR
  have N0 : N≠0 := by
    have H : 1≤N := (Nat.le_floor_iff R0).mpr (by simpa only [Nat.cast_one] using hR)
    omega
  have steps (x : α) (hx : x∈A) : T (bin x)≤d x ∧ d x<2*T (bin x) := by
    have one := (bounds x hx).1
    have d0 : 0≤d x := zero_le_one.trans one
    have nx : ⌊d x⌋₊≠0 := by
      have H : 1≤⌊d x⌋₊ := (Nat.le_floor_iff d0).mpr (by simpa only [Nat.cast_one] using one)
      omega
    obtain ⟨hl,hu⟩ := (Nat.log2_eq_iff nx).mp (rfl : Nat.log2 ⌊d x⌋₊=bin x)
    refine ⟨(show (2:ℝ)^(bin x)≤(⌊d x⌋₊:ℝ) by exact_mod_cast hl).trans (Nat.floor_le d0),?_⟩
    have hu' := (Nat.floor_lt d0).mp hu
    push_cast at hu'
    simpa only [T,pow_succ,mul_comm] using hu'
  have hbin (x : α) (hx : x∈A) : bin x ∈ Finset.range (J+1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_add_one_of_le
    apply (Nat.le_log2 N0).mpr
    apply (Nat.le_floor_iff R0).mpr
    simpa only [Nat.cast_pow,Nat.cast_ofNat,T] using (steps x hx).1.trans (bounds x hx).2
  have Jstep : T J≤R := by
    have hl := (Nat.le_log2 N0).mp (show J≤Nat.log2 N from le_rfl)
    exact (show (2:ℝ)^J≤(N:ℝ) by exact_mod_cast hl).trans (Nat.floor_le R0)
  have T1 (j : ℕ) : 1≤T j := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hT (j : ℕ) (hj : j∈Finset.range (J+1)) : T j≤R :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans Jstep
  have qpow (j : ℕ) : T j^(b-a)=q^j := by
    unfold q T
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  have sumq : (∑ j∈Finset.range (J+1),q^j) ≤ q/(q-1)*R^(b-a) := by
    have g : (∑ j∈Finset.range (J+1),q^j)≤q^(J+1)/(q-1) := by
      apply (le_div_iff₀ (sub_pos.mpr q1)).mpr
      rw [geom_sum_mul]
      linarith
    refine g.trans ?_
    have he : q^J≤R^(b-a) := (qpow J).symm.trans_le
      (Real.rpow_le_rpow (zero_le_one.trans (T1 J)) Jstep (sub_nonneg.mpr hab.le))
    calc
      _ = q^J*(q/(q-1)) := by rw [pow_succ,mul_div_assoc]
      _ ≤ R^(b-a)*(q/(q-1)) :=
        mul_le_mul_of_nonneg_right he (div_nonneg (zero_lt_one.trans q1).le (sub_nonneg.mpr q1.le))
      _ = _ := mul_comm _ _
  rw [← Finset.sum_fiberwise_of_maps_to hbin]
  calc
    _ ≤ ∑ j∈Finset.range (J+1), C*(2:ℝ)^b*q^j := by
      apply Finset.sum_le_sum
      intro j hj
      let F := A.filter fun x => bin x=j
      have sub : F⊆A.filter (fun x => d x<2*T j) := by
        intro x hx
        have h := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨h.1,h.2 ▸ (steps x h.1).2⟩
      have card : (F.card:ℝ)≤C*(2*T j)^b := (by exact_mod_cast Finset.card_le_card sub :
        (F.card:ℝ) ≤ ((A.filter fun x => d x<2*T j).card:ℝ)).trans
        (count _ (by linarith [T1 j]) (by linarith [hT j hj]))
      have weights (x : α) (hx : x∈F) : (d x)^(-a)≤(T j)^(-a) := by
        have h := Finset.mem_filter.mp hx
        exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (T1 j)) (h.2 ▸ (steps x h.1).1) (neg_nonpos.mpr ha)
      change (∑ x∈F, (d x)^(-a))≤_
      calc
        _ ≤ ∑ _x∈F, (T j)^(-a) := Finset.sum_le_sum weights
        _ = (F.card:ℝ)*(T j)^(-a) := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ C*(2*T j)^b*(T j)^(-a) := mul_le_mul_of_nonneg_right card (by positivity)
        _ = _ := by
          rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (zero_le_one.trans (T1 j)),
            ← mul_assoc C, mul_assoc (C*(2:ℝ)^b), ← Real.rpow_add (zero_lt_one.trans_le (T1 j)),
            ← sub_eq_add_neg, qpow]
    _ = (C*(2:ℝ)^b)*(∑ j∈Finset.range (J+1),q^j) := (Finset.mul_sum _ _ _).symm
    _ ≤ C*dyadicCountConstant a b * R^(b-a) := by
      have h := mul_le_mul_of_nonneg_left sumq (show 0≤C*(2:ℝ)^b from by positivity)
      unfold dyadicCountConstant
      dsimp [q] at h
      simpa only [mul_assoc] using h

#print axioms dyadic_weight_sum

end
end KiwiLean.R404

