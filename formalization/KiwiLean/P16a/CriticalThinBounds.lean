module

public import KiwiLean.P16a.CriticalThinCover
public import KiwiLean.P16a.FastBicycle

/-! Comparison of both branches of the color bound to the required
edge count and expansion factor. -/

@[expose] public section
namespace KiwiLean.P16a.CriticalThin
open Finset Real

variable {L J U b X Y : ℝ} {e v w k ℓ : ℕ}

namespace Scale
variable (h : Scale L J U b ℓ)
include h

lemma cardinal (hx : X ≤ L/2+1) (hv : (v:ℝ) ≤ exp X)
    (he : exp (L-U-6*J) ≤ (e:ℝ)) : 4*v ≤ e := by
  have hc : 4 ≤ exp J := by rw [h.ep]; linarith only [h.large]
  have hu := mul_le_mul hc hv (Nat.cast_nonneg _) (exp_pos J).le
  rw [← exp_add] at hu
  exact_mod_cast hu.trans ((exp_le_exp.mpr
    (by linarith only [h.u_small,h.j,hx] : J+X ≤ L-U-6*J)).trans he)

lemma color (hy : 0 ≤ Y) (hyx : Y ≤ X) (hv : (v:ℝ) ≤ exp X)
    (he : exp (L-U-6*J) ≤ (e:ℝ)) (hk : (k:ℝ) ≤ exp (budget L J U b ℓ X Y+3*J))
    (hv' : 0 < v) (hk' : 0 < k) :
    exp (Y+Y/ℓ+b+5*J) ≤ colorBound e v k := by
  have hc : 16 ≤ exp J := by rw [h.ep]; linarith only [h.large]
  have hd : 0 ≤ Y/ℓ := div_nonneg hy h.ell.le
  unfold colorBound
  refine le_min ((le_div_iff₀ (by positivity)).mpr ?_) ((le_div_iff₀ (by positivity)).mpr ?_)
  · calc
      _ ≤ exp (Y+Y/ℓ+b+5*J) * (exp J * exp (budget L J U b ℓ X Y+3*J)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hc]) hk
          (by positivity) (exp_pos J).le) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add,← exp_add]
        exact le_trans (exp_le_exp.mpr (by unfold budget; linarith only [hyx,h.j])) he
  · calc
      _ ≤ exp (Y+Y/ℓ+b+5*J) * (exp J * exp X * (exp (budget L J U b ℓ X Y+3*J))^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hc hv (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) hk 2) (by positivity) (by positivity)) (exp_pos _).le
      _ ≤ (exp (L-U-6*J))^2 := by
        rw [sq,sq,← exp_add,← exp_add,← exp_add,← exp_add,← exp_add]
        apply exp_le_exp.mpr
        unfold budget
        linarith only [h.j,h.bl,hd]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) he 2

lemma expand (hy : 0 ≤ Y) (hw : (w:ℝ) ≤ exp Y) :
    2 ≤ exp (1+Y/ℓ) ∧ 2*(w:ℝ) < exp (1+Y/ℓ)^ℓ ∧
    4*exp (1+Y/ℓ)*(w:ℝ) ≤ exp (Y+Y/ℓ+b+5*J) := by
  have he := h.ell
  have hd : 0 ≤ Y/ℓ := div_nonneg hy he.le
  have hc : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  refine ⟨hc.trans (exp_le_exp.mpr (by linarith only [hd])),?_,?_⟩
  · refine (mul_le_mul hc hw (by positivity) (exp_pos _).le).trans_lt ?_
    rw [← exp_add,← exp_nat_mul,exp_lt_exp,mul_add,mul_div_cancel₀ _ he.ne']
    linarith only [h.len]
  · have hc' : 4 ≤ exp J := by rw [h.ep]; linarith only [h.large]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hc' (exp_pos _).le) hw
      (by positivity) (by positivity)).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [h.bl,h.j]

lemma surplus (hy : 0 ≤ Y) :
    8*((gain U J b + (∅ : Finset ℕ).card + 2*(4*gain U J b) : ℕ):ℝ) ≤
      exp (Y+Y/ℓ+b+5*J) := by
  have hd : 0 ≤ Y/ℓ := div_nonneg hy h.ell.le
  have hc : 72 ≤ exp J := by rw [h.ep]; linarith only [h.large]
  rw [card_empty,add_zero]
  push_cast
  refine le_trans (b := 72*(gain U J b:ℝ)) (le_of_eq (by ring)) ?_
  refine (mul_le_mul hc h.gain_le (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [h.j,hy,hd]

end Scale
end KiwiLean.P16a.CriticalThin
