import KiwiLean.R199.SieveBands
import KiwiLean.R199.LightWords

/-!
# R199 §7: local avoidance inside a light band
-/

namespace KiwiLean.R199.Sieve

open Finset Filter Real
noncomputable section

theorem survivors_eq (P : Finset ℕ) (N : ℕ) :
    survivors P N = segment N \ hit P N := by
  ext n
  simp only [mem_survivors,Nat.floor_natCast,hit,multiples]
  grind

private theorem lost {P : Finset ℕ} {U j : ℕ}
    {X : ℝ} (hx : 0 ≤ X) (hi : X ≤ 3^(8*(U*j))) :
    ((survivors (base P j) X).card:ℝ) ≤
      ((survivors P X).card:ℝ) + X * mass (band P U j) := by
  have sub : survivors (base P j) X ⊆ survivors P X ∪ hit (band P U j) ⌊X⌋₊ := by
    intro n hn
    obtain ⟨hl,ha⟩ := mem_survivors.mp hn
    by_cases h : ∀ p ∈ P, ¬p ∣ n
    · exact mem_union_left _ (mem_survivors.mpr ⟨hl,h⟩)
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    obtain ⟨hpos,hhi⟩ := mem_Icc.mp hl
    have low : (p:ℝ) ≤ X :=
      (Nat.cast_le.mpr ((Nat.le_of_dvd hpos hd).trans hhi)).trans (Nat.floor_le hx)
    have hband : p ∈ band P U j :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,low.trans hi⟩,fun h => ha p h hd⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hband,mem_filter.mpr ⟨hl,hd⟩⟩)
  refine (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add_right ((hit_bound _ _).trans (mul_le_mul_of_nonneg_right
    (Nat.floor_le hx) (mass_nonneg _))) _

private theorem floor_control {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {r U j : ℕ} (hU : 8+8*r ≤ U) (hj : 1 ≤ j) :
    ((base P j).card+1:ℝ)^r ≤ 3^(2*(U*j)) := by
  have sub : base P j ⊆ segment ⌊(3:ℝ)^(8*j)⌋₊ := by
    intro p hp
    obtain ⟨hp,hle⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(hP p hp).pos,Nat.le_floor hle⟩
  have le : ((base P j).card:ℝ) ≤ 3^(8*j) :=
    (Nat.cast_le.mpr ((card_le_card sub).trans_eq (card_segment _))).trans
      (Nat.floor_le (by positivity))
  have small : ((base P j).card+1:ℝ) ≤ 3^(9*j) := by
    have b : 1 ≤ (3:ℝ)^(8*j) := one_le_pow₀ (by norm_num)
    have c := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : 8*j+1 ≤ 9*j)
    rw [pow_succ] at c
    linarith
  apply (pow_le_pow_left₀ (by positivity) small r).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.mul_le_mul_right j hU])

theorem local_lower {C ρ X : ℝ} {P : Finset ℕ} {r U j : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hC : mass P ≤ C) (hρ : 0 < ρ)
    (hρ' : ρ ≤ exp (-(2*C))) (hr : C^r/r.factorial ≤ ρ/8)
    (hU : 8+8*r ≤ U) (hj : 1 ≤ j)
    (hband : mass (band P U j) ≤ ρ/8)
    (hbig : 8/ρ ≤ 3^(2*(U*j)))
    (lo : 3^(4*(U*j)) ≤ X) (hi : X ≤ 3^(8*(U*j))) :
    (ρ/2)*X ≤ ((survivors P X).card:ℝ) := by
  have hx : 0 ≤ X := le_trans (by positivity) lo
  have hp (p : ℕ) (hp : p ∈ base P j) := hP p (mem_filter.mp hp).1
  have hm := (mass_mono (show base P j ⊆ P from filter_subset _ _)).trans hC
  have he : ρ ≤ survival (base P j) :=
    hρ'.trans ((exp_le_exp.mpr (by linarith)).trans (survival_bounds hp).1)
  have tail : mass (base P j)^r/r.factorial ≤ ρ/8 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg _) hm r)
      (by positivity)).trans hr
  have floor : ((base P j).card+1:ℝ)^r ≤ X*(ρ/8) := by
    apply (floor_control hP hU hj).trans
    have hsq : (3:ℝ)^(2*(U*j))*3^(2*(U*j)) ≤ X := by
      rwa [← pow_add,show 2*(U*j)+2*(U*j)=4*(U*j) by omega]
    rw [div_le_iff₀ hρ] at hbig
    linarith [mul_le_mul_of_nonneg_left hbig (show (0:ℝ) ≤ 3^(2*(U*j)) by positivity),
      mul_le_mul_of_nonneg_right hsq hρ.le]
  have sieve := (abs_le.mp (sieve_bound r hp hx)).1
  linarith [lost hx hi (P := P),mul_le_mul_of_nonneg_left he hx,
    mul_le_mul_of_nonneg_left tail hx,mul_le_mul_of_nonneg_left hband hx]

end
end KiwiLean.R199.Sieve
