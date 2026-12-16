import KiwiLean.R552.VacancySlack
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # The finite one-step ratio with explicit uniform error -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.Profile.Near

variable {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph (A ⊕ B)}
    {r l j : ℕ}

def count (G : SimpleGraph (A ⊕ B)) (j : ℕ) : ℕ :=
  if j ≤ Fintype.card A then matchingCount G (Fintype.card A-j) else 0

def error (G : SimpleGraph (A ⊕ B)) (j : ℕ) : ℝ :=
  (deficit G (Fintype.card A-(j+1)) : ℝ) / count G (j+1)

lemma count_zero (h : Near G r) (ha : 3*r < Fintype.card A)
    (hb : Fintype.card A ≤ Fintype.card B) : 0 < count G 0 := by
  simpa only [count,Nat.zero_le,ite_true,Nat.sub_zero] using h.saturated _ ha hb le_rfl

theorem finite_ratio (h : Near G r) (hb : Fintype.card B = Fintype.card A + l)
    (hj : 3*(r+j+1) < Fintype.card A) :
    ((Fintype.card A : ℝ) - j) * count G j =
      ((j+1 : ℝ) * (j+1+l : ℝ) - error G j) * count G (j+1) ∧
    0 ≤ error G j ∧
    error G j ≤ 2 * ((j+1 : ℝ) * (j+1+l : ℝ)) * ((r : ℝ)/Fintype.card A) := by
  let t := Fintype.card A-(j+1)
  have hc : count G (j+1) = matchingCount G t := ite_eq_left (by omega)
  have hc' : count G j = matchingCount G (t+1) := by
    rw [count,ite_eq_left (by omega)]
    congr 1; omega
  have hp := h.saturated t (by omega) (by omega) (by omega)
  have hs := h.step t
  have hu := h.deficit_bound t
  have he : Fintype.card A - t = j+1 := by omega
  have he' : Fintype.card B - t = j+1+l := by omega
  rw [he,he'] at hs hu
  rw [hc',error,hc]
  have hpos : (0 : ℝ) < matchingCount G t := by exact_mod_cast hp
  refine ⟨?_,by positivity,?_⟩
  · have ht : (Fintype.card A : ℝ) - j = ↑(t+1) := by
      rw [← Nat.cast_sub (by omega)]
      congr 1; omega
    rw [ht,sub_mul,div_mul_cancel₀ _ hpos.ne',eq_sub_iff_add_eq]
    exact_mod_cast hs
  · have hm : 0 < Fintype.card A := by omega
    rw [← mul_div_assoc,div_le_div_iff₀ hpos (by positivity)]
    have hz : Fintype.card A ≤ 2 * (t-r) := by omega
    have hu' : deficit G t * Fintype.card A ≤ 2 * ((j+1)*(j+1+l)) * r * matchingCount G t := by
      refine le_trans (Nat.mul_le_mul_left _ hz) ?_
      calc
        _ = 2 * ((t-r)*deficit G t) := by ring
        _ ≤ _ := by
          refine le_trans (Nat.mul_le_mul_left 2 hu) ?_
          exact le_of_eq (by ring)
    exact_mod_cast hu'

#print axioms finite_ratio
end KiwiLean.R552.Profile.Near
