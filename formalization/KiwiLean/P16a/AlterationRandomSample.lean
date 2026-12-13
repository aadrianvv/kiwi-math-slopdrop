module

public import KiwiLean.P16a.AlterationRandomCount

/-! Average the full witness count over all samples of a prescribed size. -/
@[expose] public section
namespace KiwiLean.P16a.Critical.Alteration
open Finset

variable {P : Finset ℕ} {X : Finset (Finset ℕ)} {m t L : ℕ} {Z : ℝ}

def charge (P : Finset ℕ) (r L : ℕ) (T : Finset (Finset ℕ)) :=
  ∑ s ∈ range (L+1), ∑ S ∈ P.powersetCard s, (T ∩ S.powersetCard r).card.choose (s+1)

private lemma one_set (hx : 0 < X.card) (m r s : ℕ) {S : Finset ℕ} (hS : S.card ≤ L) :
    (↑(∑ T ∈ X.powersetCard m, (T ∩ S.powersetCard r).card.choose (s+1)) : ℝ) ≤
      (X.card.choose m:ℝ) * m.choose (s+1) * (2^L / (X.card:ℝ))^(s+1) := by
  let Y := X ∩ S.powersetCard r
  have he : ∑ T ∈ X.powersetCard m, (T ∩ S.powersetCard r).card.choose (s+1) =
      ∑ T ∈ X.powersetCard m, (T ∩ Y).card.choose (s+1) := by
    refine sum_congr rfl fun T hT => ?_
    unfold Y
    rw [← inter_assoc, inter_eq_left.mpr (mem_powersetCard.mp hT).1]
  rw [he]
  refine charge_bound inter_subset_left hx _ _ ?_
  rw [mul_div_cancel₀ _ (by positivity : (X.card:ℝ) ≠ 0)]
  have hs : Y ⊆ S.powerset := fun A h =>
    mem_powerset.mpr (mem_powersetCard.mp (mem_inter.mp h).2).1
  have hh := card_le_card hs
  rw [card_powerset] at hh
  exact_mod_cast hh.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hS)

private lemma one_size (hx : 0 < X.card) (r s : ℕ) (hs : s ≤ L)
    (hb : ((P.card:ℝ)+1)*m*2^L ≤ (X.card:ℝ)*Z) :
    (↑(∑ T ∈ X.powersetCard m, ∑ S ∈ P.powersetCard s,
      (T ∩ S.powersetCard r).card.choose (s+1)) : ℝ) ≤ (X.card.choose m:ℝ)*Z^(s+1) := by
  let b := (2:ℝ)^L / X.card
  have he : ((P.card:ℝ)+1)*m*b ≤ Z := by
    unfold b
    rw [← mul_div_assoc, div_le_iff₀' (by positivity)]
    exact hb
  have h₁ : (P.card.choose s:ℝ) ≤ ((P.card:ℝ)+1)^(s+1) := by
    exact_mod_cast (Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (Nat.le_succ P.card) s).trans
        (Nat.pow_le_pow_right (Nat.succ_pos P.card) (Nat.le_succ s)))
  have h₂ : (m.choose (s+1):ℝ) ≤ (m:ℝ)^(s+1) := by exact_mod_cast Nat.choose_le_pow m (s+1)
  rw [sum_comm,Nat.cast_sum]
  calc
    _ ≤ ∑ _S ∈ P.powersetCard s, (X.card.choose m:ℝ) * m.choose (s+1) * b^(s+1) :=
      sum_le_sum fun _ h => one_set hx m r s ((mem_powersetCard.mp h).2.trans_le hs)
    _ = (X.card.choose m:ℝ) * ((P.card.choose s:ℝ) * m.choose (s+1) * b^(s+1)) := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard]
      ring
    _ ≤ (X.card.choose m:ℝ) * (((P.card:ℝ)+1)*m*b)^(s+1) := by
      rw [mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
          (by unfold b; positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold b; positivity) he _) (by positivity)

theorem sample (r : ℕ) (hm : 0 < m) (hx : m ≤ X.card) (hz : 1 ≤ Z)
    (hb : ((P.card:ℝ)+1)*m*2^L ≤ (X.card:ℝ)*Z)
    (hcost : ((L:ℝ)+1)*Z^(L+1) < t) :
    ∃ T ∈ X.powersetCard m, charge P r L T < t := by
  let Ω := X.powersetCard m
  have hw : Ω.card = X.card.choose m := card_powersetCard _ _
  have hw' : 0 < (Ω.card:ℝ) := Nat.cast_pos.mpr (by rw [hw]; exact Nat.choose_pos hx)
  have hc : (↑(∑ T ∈ Ω, charge P r L T) : ℝ) < (Ω.card:ℝ) * t := by
    unfold charge
    rw [sum_comm,Nat.cast_sum]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hcost hw')
    calc
      _ ≤ ∑ _s ∈ range (L+1), (Ω.card:ℝ) * Z^(L+1) := by
        refine sum_le_sum fun s h => ?_
        have hs := Nat.lt_succ_iff.mp (mem_range.mp h)
        rw [hw]
        exact (one_size (hm.trans_le hx) r s hs hb).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz (Nat.succ_le_succ hs)) (by positivity))
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add_one]
        ring
  by_contra! h
  have hh : Ω.card * t ≤ ∑ T ∈ Ω, charge P r L T := by
    simpa only [smul_eq_mul] using Ω.card_nsmul_le_sum _ t h
  exact hc.not_ge (by exact_mod_cast hh)

end KiwiLean.P16a.Critical.Alteration
