import KiwiLean.P4b.MidpointGap
import KiwiLean.P4b.ExponentialTail
import Mathlib.Topology.Order.Compact

/-! Uniform weighted estimates for Hurst and time derivatives. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

def band (l : ℝ) : Set ℝ := Icc l (1-l)

variable {l m h t u C : ℝ}

theorem band_pos (hl : 0 < l) (hh : h ∈ band l) : 0 < h := hl.trans_le hh.1
theorem band_upper (hl : 0 < l) (hh : h ∈ band l) : h < 1 := by linarith [hh.2]

def Shapes (l C : ℝ) : Prop :=
  ∀ h ∈ band l, ∀ m : ℝ, 0 < m → m ≤ h → m ≤ 1-h → ∀ t : ℝ, 0 < t →
    |variation h t| ≤ C * (1+t) * lagWeight m t ∧
    |speed h t| ≤ C * min t 1 * exp (-m*t)

private theorem pair_bound (F G : ℝ → ℝ → ℝ)
    (hF : ∀ p : ℝ × ℝ, 0 < p.1 → ContinuousAt (fun z : ℝ × ℝ ↦ F z.1 z.2) p)
    (hG : ∀ p : ℝ × ℝ, 0 < p.1 → ContinuousAt (fun z : ℝ × ℝ ↦ G z.1 z.2) p)
    (hl : 0 < l) :
    ∃ B : ℝ, 0 < B ∧ ∀ h ∈ band l, ∀ t ∈ Icc (0:ℝ) 1,
      |F h t| ≤ B ∧ |G h t| ≤ B := by
  let f (z : ℝ × ℝ) := |F z.1 z.2| + |G z.1 z.2|
  have hc : ContinuousOn f (band l ×ˢ Icc (0:ℝ) 1) := by
    intro z hz
    have hh : 0 < z.1 := band_pos hl hz.1
    exact ((hF z hh).abs.add (hG z hh).abs).continuousWithinAt
  have hc' : IsCompact (band l ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hc'.bddAbove_image hc
  refine ⟨max B 1, by positivity, ?_⟩
  intro h hh t ht
  have he : |F h t| + |G h t| ≤ B :=
    hB (mem_image_of_mem f (show (h,t) ∈ band l ×ˢ Icc (0:ℝ) 1 from ⟨hh,ht⟩))
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (he.trans (le_max_left _ _)),
    (le_add_of_nonneg_left (abs_nonneg _)).trans (he.trans (le_max_left _ _))⟩

theorem uniform_shapes (hl : 0 < l) : ∃ C : ℝ, 0 < C ∧ Shapes l C := by
  obtain ⟨B,hB,hb⟩ := pair_bound varQuot speedQuot (fun _ ↦ varQuot_continuous)
    (fun _ ↦ speedQuot_continuous) hl
  let C := max (B*exp 1) 50
  have hc : 50 ≤ C := le_max_right _ _
  have hc' : 0 < C := by linarith
  refine ⟨C,hc',?_⟩
  intro h hh m hm hm₁ hm₂ t ht
  have ha := band_pos hl hh
  have hh' := band_upper hl hh
  rcases le_total t 1 with ht' | ht'
  · obtain ⟨hv,hs⟩ := hb h hh t ⟨ht.le,ht'⟩
    have he : B ≤ C * exp (-m*t) := by
      have hx : m*t ≤ 1 := (mul_le_of_le_one_left ht.le (hm₁.trans hh'.le)).trans ht'
      calc
        B ≤ B * exp (1 + -m*t) := le_mul_of_one_le_right hB.le (one_le_exp (by linarith))
        _ ≤ C * exp (-m*t) := by rw [exp_add, ← mul_assoc]; exact
            mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
    rw [variation_eq ha ht, speed_eq ha ht, abs_mul, abs_mul, abs_of_pos ht,
      abs_of_nonneg (sq_nonneg t), min_eq_left ht', lagWeight, min_eq_left (show t^2 ≤ 1 by nlinarith)]
    constructor
    · have h' := mul_le_mul_of_nonneg_left (hv.trans he) (sq_nonneg t)
      nlinarith only [h', show 0 ≤ C*t*t^2*exp (-m*t) by positivity]
    exact (mul_le_mul_of_nonneg_left (hs.trans he) ht.le).trans_eq (by ring)
  rw [lagWeight, min_eq_right (show 1 ≤ t^2 by nlinarith), min_eq_right ht', one_mul]
  constructor
  · refine (variation_bound ha hh' hm₁ hm₂ ht).trans ?_
    unfold mode
    gcongr
  refine (speed_bound ha hh' hm₁ hm₂ ht).trans ?_
  rw [mul_one, mode]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

#print axioms uniform_shapes
end
end KiwiLean.P4b
