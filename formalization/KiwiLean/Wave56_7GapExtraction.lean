module

public import KiwiLean.Wave56_7TwoStepProof

/-! The positive residues force two distinct positive zeros to lie on
opposite sides of some positive pole. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open Finset Set Polynomial

/-- A positive sum of simple fractions in the squared variable decreases
strictly in every interval containing no positive pole. -/
private theorem pole_between_of_equal_sums (s : Finset ℝ) (hs : s.Nonempty)
    (ρ : ℝ → ℝ) (hρ : ∀ p ∈ s, 0 < ρ p) (hp0 : ∀ p ∈ s, 0 < p)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hxs : x ∉ s) (hys : y ∉ s)
    (hsum : (∑ p ∈ s, ρ p/(x^2-p^2)) = ∑ p ∈ s, ρ p/(y^2-p^2)) :
    ∃ p ∈ s, p ∈ Ioo x y := by
  by_contra h
  have hy : 0 < y := hx.trans hxy
  have hsquares : x^2 < y^2 := (sq_lt_sq₀ hx.le hy.le).mpr hxy
  have hterm (p : ℝ) (hp : p ∈ s) : ρ p/(y^2-p^2) < ρ p/(x^2-p^2) := by
    have hmono : x^2-p^2 < y^2-p^2 := sub_lt_sub_right hsquares _
    have hpx : p ≠ x := fun e => hxs (e ▸ hp)
    have hpy : p ≠ y := fun e => hys (e ▸ hp)
    have hratio : (1 : ℝ)/(y^2-p^2) < 1/(x^2-p^2) := by
      rcases lt_or_gt_of_ne hpx with hlo | hhi
      · have hsq := (sq_lt_sq₀ (hp0 p hp).le hx.le).mpr hlo
        exact one_div_lt_one_div_of_lt (sub_pos.mpr hsq) hmono
      · have hupper : y < p := by
          by_contra! h'
          exact h ⟨p,hp,hhi,lt_of_le_of_ne h' hpy⟩
        have hsq := (sq_lt_sq₀ hy.le (hp0 p hp).le).mpr hupper
        exact one_div_lt_one_div_of_neg_of_lt (sub_neg.mpr hsq) hmono
    simpa only [← div_eq_mul_one_div] using mul_lt_mul_of_pos_left hratio (hρ p hp)
  have hstrict := sum_lt_sum_of_nonempty hs hterm
  rw [hsum] at hstrict
  exact (lt_irrefl _) hstrict

/-- Every gap between two positive roots of the upper Eulerian polynomial
contains a positive root of the polynomial two degrees earlier. -/
theorem eulerianCayleyTwoStep : EulerianCayleyTwoStep := by
  intro k x y hx hy hxy hGx hGy _
  have hnonzero (p : ℝ) (hp : 0 < p) (hG : (eulerC (k+2)).eval p = 0) :
      (eulerEdge k).eval p ≠ 0 := by
    intro hzero
    have hpos := euler_edge_positive_derivative_product k p hp hzero
    rw [hG, zero_mul] at hpos
    exact (lt_irrefl _) hpos
  have hnotMem (p : ℝ) (hp : 0 < p) (hG : (eulerC (k+2)).eval p = 0) :
      p ∉ edgePoles k := fun h => hnonzero p hp hG (mem_edgePoles.mp h).2
  obtain ⟨c, ρ, _, hρ, hexp⟩ := euler_edge_expansion k
  have heqX := hexp x (hnonzero x hx.1 hGx)
  have heqY := hexp y (hnonzero y hy.1 hGy)
  simp only [hGx, zero_div] at heqX
  simp only [hGy, zero_div] at heqY
  have hsum := add_left_cancel (heqX.symm.trans heqY)
  have hs : (edgePoles k).Nonempty := ⟨1, mem_insert_self _ _⟩
  obtain ⟨p, hp, hgap⟩ := pole_between_of_equal_sums (edgePoles k) hs ρ hρ
    (fun _ hp => (mem_edgePoles.mp hp).1) hx.1 hxy
    (hnotMem x hx.1 hGx) (hnotMem y hy.1 hGy) hsum
  have hF := (mem_edgePoles.mp hp).2
  rw [eulerEdge_eval] at hF
  have hp1 : p < 1 := hgap.2.trans hy.2
  have hsq : p^2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ (hx.1.trans hgap.1).le zero_le_one).mpr hp1
  exact ⟨p, hgap, (mul_eq_zero.mp hF).resolve_left (sub_ne_zero.mpr hsq.ne)⟩

#print axioms eulerianCayleyTwoStep

end KiwiLean.Wave56_7
