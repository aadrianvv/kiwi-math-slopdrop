import KiwiLean.R411.CentralInterpolation
import Mathlib.Analysis.MeanInequalities

/-! # The envelope at the first positive node

The deleted product is bounded by the arithmetic mean of its factors.
Bernoulli's inequality compares the means at the node and at the cutoff,
retaining a factor of the node location.
-/

noncomputable section
namespace KiwiLean.R411.Central
open Real Finset

variable {r : ℕ} {β B A c u : ℝ} {z : Fin (r-1) → ℝ}

def mass (r : ℕ) (β t : ℝ) := 1-(β*t-1)/((r:ℝ)-2)

theorem first_product (hr : 3 ≤ r) (hz : ∀ i, 0 < z i) (hβ : deriv (Q z) 0 = -β)
    (i : Fin (r-1)) (hi : ∀ j, z i ≤ z j) :
    0 ≤ deleted z i (z i) ∧ 0 ≤ mass r β (z i) ∧
    deleted z i (z i) ≤ mass r β (z i) ^ (r-2) := by
  let s := univ.erase i
  let v := fun j => 1-z i/z j
  have hh (j : Fin (r-1)) (_ : j ∈ s) : 0 ≤ v j :=
    sub_nonneg.mpr ((div_le_one (hz j)).mpr (hi j))
  have hs : s.card = r-2 := by simp [s,card_erase_of_mem,Nat.sub_sub]
  have hr' : 0 < (r:ℝ)-2 := by linarith [show (3:ℝ) ≤ r by exact_mod_cast hr]
  have hs' : (s.card:ℝ) = r-2 := by rw [hs,Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat]
  have hb : (∑ j, 1/z j) = β := by
    rw [(Q_deriv z 0).deriv] at hβ
    simpa only [deleted_zero,sum_neg_distrib,neg_inj] using hβ
  have hv : (∑ j ∈ s, v j) / (s.card:ℝ) = mass r β (z i) := by
    unfold v mass
    have eq : (∑ j ∈ s, z i/z j) = β * z i - 1 := by
      rw [← hb, show (∑ j, 1/z j) = 1/z i + ∑ j ∈ s, 1/z j from
        (add_sum_erase univ _ (mem_univ i)).symm]
      rw [add_mul,one_div,inv_mul_cancel₀ (hz i).ne',sum_mul,add_comm,add_sub_cancel_right]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hs',eq]
    field_simp
  have hp := prod_nonneg hh
  have hm : 0 ≤ mass r β (z i) := hv ▸ div_nonneg (sum_nonneg hh) (by positivity)
  have he := Real.geom_mean_le_arith_mean s (fun _ => 1) v (fun _ _ => zero_le_one)
    (by simp [hs]; omega) hh
  simp only [one_mul,Real.rpow_one,sum_const,nsmul_eq_mul,mul_one,hv] at he
  have ht := pow_le_pow_left₀ (Real.rpow_nonneg hp _) he s.card
  rw [← Real.rpow_mul_natCast hp, inv_mul_cancel₀ (by linarith : (s.card:ℝ) ≠ 0),
    Real.rpow_one,hs] at ht
  exact ⟨hp,hm,ht⟩

theorem mass_decay (hr : 3 ≤ r) (hc : 0 < c) (hu : c ≤ u) (hb : 0 < β)
    (ht : 1 ≤ β*c) (hp : 0 ≤ mass r β u) :
    u * mass r β u ^ (r-2) ≤ c * mass r β c ^ (r-2) := by
  have hr' : 0 < (r:ℝ)-2 := by linarith [show (3:ℝ) ≤ r by exact_mod_cast hr]
  have hd : mass r β u ≤ mass r β c := by
    unfold mass
    gcongr
  rcases hp.eq_or_lt with he|he
  · have hh := hp.trans hd
    rw [← he,zero_pow (by omega : r-2 ≠ 0),mul_zero]
    positivity
  have hm : mass r β u ≤ 1 := by
    refine hd.trans ?_
    unfold mass
    exact sub_le_self _ (div_nonneg (sub_nonneg.mpr ht) hr'.le)
  have hs := one_add_mul_le_pow
    (show -2 ≤ (mass r β c - mass r β u)/mass r β u by
      exact (by norm_num : (-2:ℝ) ≤ 0).trans (div_nonneg (sub_nonneg.mpr hd) he.le)) (r-2)
  have heq : ((r-2:ℕ):ℝ) * ((mass r β c - mass r β u)/mass r β u) =
      β*(u-c)/mass r β u := by
    rw [← mul_div_assoc,Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat]
    congr 1
    unfold mass
    field_simp
    ring
  rw [heq,show 1+(mass r β c - mass r β u)/mass r β u = mass r β c/mass r β u by
    field_simp; ring,div_pow] at hs
  have hx : u/c ≤ 1+β*(u-c)/mass r β u := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hu)]
  rw [mul_comm c, ← div_le_div_iff₀ hc (pow_pos he (r-2))]
  exact hx.trans hs

theorem first_energy (hr : 3 ≤ r) (hz : ∀ i, 0 < z i) (hβ : deriv (Q z) 0 = -β)
    (i : Fin (r-1)) (hi : ∀ j, z i ≤ z j)
    (hc : 0 < c) (hu : c ≤ z i) (hub : z i ≤ B) (ha : 0 < A)
    (hb : 0 < β) (ht : 1 ≤ β*c) :
    z i * √(P z A B (z i)) ≤ c * energy r (A*B) β c (c/B) := by
  obtain ⟨hd,hp,hq⟩ := first_product hr hz hβ i hi
  have hi' := hz i
  have hB := hi'.trans_le hub
  have hl : 0 ≤ 2-z i/B := by linarith [(div_le_one hB).mpr hub]
  have hw : √(P z A B (z i)) = √((2-z i/B)/(z i*A))*deleted z i (z i) := by
    have e : P z A B (z i) = (2-z i/B)/(z i*A)*deleted z i (z i)^2 := by
      rw [P,node_deriv_split z i,node_split z i,div_self hi'.ne',sub_self,zero_mul,zero_mul,
        zero_pow (by decide : 2 ≠ 0),zero_add,add_zero,width]
      field_simp
    rw [e,Real.sqrt_mul (by positivity),Real.sqrt_sq hd]
  have h1 : √((2-z i/B)/(z i*A)) ≤ √((2-c/B)/(c/B*(A*B))) := by
    rw [show c/B*(A*B) = c*A by field_simp]
    apply Real.sqrt_le_sqrt
    exact (div_le_div_of_nonneg_left hl (by positivity) (mul_le_mul_of_nonneg_right hu ha.le)).trans
      (div_le_div_of_nonneg_right (sub_le_sub_left (div_le_div_of_nonneg_right hu hB.le) _)
        (by positivity))
  have h2 := mass_decay hr hc hu hb ht hp
  rw [hw,mul_left_comm,energy,mul_left_comm c]
  exact mul_le_mul h1 ((mul_le_mul_of_nonneg_left hq hi'.le).trans h2)
    (mul_nonneg hi'.le hd) (by positivity)

#print axioms first_product
#print axioms mass_decay
#print axioms first_energy
end KiwiLean.R411.Central
