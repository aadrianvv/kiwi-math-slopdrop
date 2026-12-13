import KiwiLean.P6b.TwoPartBaseline
import KiwiLean.P6b.ProfileOffsets

/-! Explicit windows in the two-class regime. The strict score loss
per unit displacement is stronger than the general gamma estimate. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6b.Deletion KiwiLean.P6b.Extremes Filter Topology
noncomputable section

def slope (p : ℝ) := Real.log (largeMass 1 p / smallMass 1 p)
def credit (p : ℝ) := -Real.log (largeMass 1 p)
def allowance (p : ℝ) := smallMass 1 p / (largeMass 1 p-smallMass 1 p)
def decay (p : ℝ) := slope p-credit p/allowance p
def displacementCap (p : ℝ) := 3+3*slope p/decay p
def isolateCap (p : ℝ) := 2+displacementCap p/allowance p

variable {p t : ℝ} {q : ℕ}

theorem pair_profile (hl : 1/2 < p) (hu : p < 1) :
    0 < smallMass 1 p ∧ smallMass 1 p < largeMass 1 p ∧
    largeMass 1 p + smallMass 1 p = 1 ∧
    (largeMass 1 p)^2 + (smallMass 1 p)^2 = p := by
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  obtain ⟨hb,hba,_,hs,hc⟩ := mass_equations (t := 1) le_rfl hlo hhi
  simp only [Nat.cast_one,one_mul] at hs hc
  exact ⟨hb,hba,hs,hc⟩

theorem window_positive (hl : 1/2 < p) (hu : p < 1) :
    0 < slope p ∧ 0 < credit p ∧ 0 < allowance p ∧ 0 < decay p ∧
    1 ≤ displacementCap p ∧ 0 ≤ isolateCap p := by
  let a := largeMass 1 p
  let b := smallMass 1 p
  obtain ⟨hb,hba,hs,_⟩ := pair_profile hl hu
  have ha : 0 < a := hb.trans hba
  have hgap : 0 < a-b := sub_pos.mpr hba
  have ha' : a < 1 := by unfold a; linarith
  have hL : 0 < slope p := Real.log_pos ((one_lt_div hb).mpr hba)
  have hc : 0 < credit p := neg_pos.mpr (Real.log_neg ha ha')
  have hα : 0 < allowance p := div_pos hb hgap
  have hsmall : credit p < b/a := by
    have hh := Real.log_lt_sub_one_of_pos (div_pos one_pos ha)
      ((one_lt_div ha).mpr ha').ne'
    rw [Real.log_div one_ne_zero ha.ne',Real.log_one,zero_sub] at hh
    have h₁ : 1/a-1 = b/a := by
      rw [sub_eq_iff_eq_add]
      rw [show b/a+1 = b/a+a/a by rw [div_self ha.ne'],← add_div]
      congr 1
      unfold a b
      linarith
    exact hh.trans_eq h₁
  have hγ : 0 < Spread.gamma 1 p := Spread.gamma_pos le_rfl
    (by norm_num; exact hl) (by simpa using hu)
  have hdec : 0 < decay p := by
    have h₁ : credit p/allowance p < (a-b)/a := by
      refine (div_lt_div_of_pos_right hsmall hα).trans_eq ?_
      change b/a/(b/(a-b)) = (a-b)/a
      have hb' : b ≠ 0 := hb.ne'
      field_simp
    exact sub_pos.mpr (h₁.trans (sub_pos.mp hγ))
  have hD : 1 ≤ displacementCap p := by
    unfold displacementCap
    linarith only [show 0 ≤ 3*slope p/decay p by positivity]
  refine ⟨hL,hc,hα,hdec,hD,?_⟩
  unfold isolateCap
  have hD' : 0 < displacementCap p := zero_lt_one.trans_le hD
  positivity

theorem window_limit (hl : 1/2 < p) (hu : p < 1)
    (hs : q*smallMass 1 p ≤ (largeMass 1 p-smallMass 1 p)*t)
    (he : Real.exp (-2*slope p) ≤ exponential p q t) :
    0 ≤ t ∧ t < displacementCap p ∧ (q:ℝ) < isolateCap p := by
  obtain ⟨_,hba,_,_⟩ := pair_profile hl hu
  obtain ⟨hL,hc,hα,hdec,_,_⟩ := window_positive hl hu
  have hqt : (q:ℝ)*allowance p ≤ t := by
    rw [allowance,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hba),mul_comm t]
    exact hs
  have ht : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) hα.le).trans hqt
  have hq : (q:ℝ) ≤ t/allowance p := (le_div_iff₀ hα).mpr hqt
  have hscore : -2*slope p ≤ -slope p*t + credit p*q := Real.exp_le_exp.mp he
  have hdt : decay p*t ≤ 2*slope p := by
    have H := mul_le_mul_of_nonneg_left hq hc.le
    rw [← mul_div_assoc,mul_comm (credit p) t,mul_div_assoc] at H
    unfold decay
    linarith only [H,hscore]
  have hcap : t < displacementCap p := by
    have H : t ≤ 2*slope p/decay p := (le_div_iff₀ hdec).mpr (by rw [mul_comm]; exact hdt)
    unfold displacementCap
    have h₃ : 2*slope p/decay p < 3*slope p/decay p :=
      div_lt_div_of_pos_right (by linarith only [hL]) hdec
    linarith only [H,h₃]
  refine ⟨ht,hcap,hq.trans_lt ?_⟩
  unfold isolateCap
  linarith only [div_lt_div_of_pos_right hcap hα]

#print axioms window_positive
#print axioms window_limit
end
end KiwiLean.P6b.TwoPart
