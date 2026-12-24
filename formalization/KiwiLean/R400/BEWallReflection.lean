import KiwiLean.R400.ThetaSlitBridge
import KiwiLean.R400.ThetaLambdaCovering

/-!
# Three disjoint reflection walls of the Bergweiler–Eremenko chart

On the open upper half-plane the hyperbolic sides of the quadrilateral
are disjoint. Each has a signed real defining function and an explicit
orientation-reversing reflection that conjugates the lambda value.
-/

namespace KiwiLean.R400.BEWallReflection

open Set Complex ReflectedSlit ThetaSlitBridge
open scoped ComplexConjugate

noncomputable section

inductive Wall
  | left
  | right
  | arc
  deriving DecidableEq

def side : Wall → ℂ → ℝ
  | .left, z => z.re
  | .right, z => 2 - z.re
  | .arc, z => 1 + (halfTurn z).re

def reflect : Wall → ℂ → ℂ
  | .left, z => -conj z
  | .right, z => -conj z + 2 + 2
  | .arc, z => -conj (halfTurn (halfTurn z + 2))

def tile : Set ℂ := {z | z ∈ upperHalf ∧ ∀ i, 0 ≤ side i z}

private theorem upper_ne {z : ℂ} (hz : z ∈ upperHalf) : z ≠ 0 := by
  intro eq
  have pos : 0 < z.im := hz
  simp [eq] at pos

private theorem inv_cont : ContinuousOn halfTurn upperHalf :=
  (continuousOn_id.inv₀ (fun _ hz => upper_ne hz)).neg

private theorem shift_upper {z : ℂ} (hz : z ∈ upperHalf) : z + 2 ∈ upperHalf := by
  change 0 < (z+2).im
  simpa using (show 0 < z.im from hz)

private theorem flip_upper {z : ℂ} (hz : z ∈ upperHalf) : -conj z ∈ upperHalf := by
  change 0 < (-conj z).im
  simpa using (show 0 < z.im from hz)

theorem side_cont (i : Wall) : ContinuousOn (side i) upperHalf := by
  cases i with
  | left => exact continuous_re.continuousOn
  | right => exact continuousOn_const.sub continuous_re.continuousOn
  | arc => exact continuousOn_const.add (continuous_re.comp_continuousOn inv_cont)

theorem reflect_cont (i : Wall) : ContinuousOn (reflect i) upperHalf := by
  cases i with
  | left => exact continuous_star.neg.continuousOn
  | right => exact ((continuous_star.neg.add continuous_const).add continuous_const).continuousOn
  | arc =>
    have H := inv_cont.comp (inv_cont.add continuousOn_const)
      (fun z hz => shift_upper (halfTurn_upper hz))
    exact H.star.neg

theorem reflect_upper (i : Wall) {z : ℂ} (hz : z ∈ upperHalf) :
    reflect i z ∈ upperHalf := by
  cases i with
  | left => exact flip_upper hz
  | right => exact shift_upper (shift_upper (flip_upper hz))
  | arc => exact flip_upper (halfTurn_upper (shift_upper (halfTurn_upper hz)))

theorem reflect_value (Λ : UpperModularData) (i : Wall) {z : ℂ} (hz : z ∈ upperHalf) :
    Λ.value (reflect i z) = conj (Λ.value z) := by
  cases i with
  | left => exact Λ.conjugates z hz
  | right =>
    rw [reflect, Λ.periodTwo _ (shift_upper (flip_upper hz)), Λ.periodTwo _ (flip_upper hz),
      Λ.conjugates _ hz]
  | arc =>
    rw [reflect, Λ.conjugates _ (halfTurn_upper (shift_upper (halfTurn_upper hz))),
      Λ.inversion _ (shift_upper (halfTurn_upper hz)), Λ.periodTwo _ (halfTurn_upper hz),
      Λ.inversion _ hz, sub_sub_cancel]

private theorem halfTurn_flip (w : ℂ) : halfTurn (-conj w) = -conj (halfTurn w) := by
  simp [halfTurn]

private theorem halfTurn_twice (w : ℂ) : halfTurn (halfTurn w) = w := by
  simp [halfTurn]

theorem side_reflect (i : Wall) (z : ℂ) : side i (reflect i z) = -side i z := by
  cases i with
  | left => simp [side, reflect]
  | right => simp [side, reflect]; ring
  | arc => rw [side, reflect, halfTurn_flip, halfTurn_twice, side]; simp; ring

private theorem arc_eq {z : ℂ} (hz : z ∈ upperHalf) :
    side .arc z = (normSq z - z.re) / normSq z := by
  have pos := Complex.normSq_pos.mpr (upper_ne hz)
  rw [side, halfTurn, neg_re, inv_re, sub_div, div_self pos.ne', sub_eq_add_neg]

private theorem circle_eq (z : ℂ) :
    normSq (z-1/2) = normSq z - z.re + 1/4 := by
  simp only [normSq_apply, sub_re, sub_im, show (1/2 : ℂ).re = 1/2 by norm_num,
    show (1/2 : ℂ).im = 0 by norm_num]
  ring

theorem wall_arc {z : ℂ} (hz : z ∈ upperHalf) :
    side .arc z = 0 ↔ normSq (z-1/2) = 1/4 := by
  rw [arc_eq hz, div_eq_zero_iff, or_iff_left (Complex.normSq_pos.mpr (upper_ne hz)).ne',
    circle_eq]
  constructor <;> intro e <;> linarith

theorem wall_fixed (i : Wall) {z : ℂ} (hz : z ∈ upperHalf)
    (onWall : side i z = 0) : reflect i z = z := by
  cases i with
  | left =>
    have re : z.re = 0 := onWall
    apply Complex.ext <;> simp [reflect, re]
  | right =>
    have re : z.re = 2 := (sub_eq_zero.mp onWall).symm
    apply Complex.ext <;> norm_num [reflect, re]
  | arc =>
    rw [reflect, halfTurn_shift_halfTurn_on_circle hz ((wall_arc hz).mp onWall)]
    simp

private theorem arc_position {z : ℂ} (hz : z ∈ upperHalf) (onWall : side .arc z = 0) :
    0 < z.re ∧ z.re < 1 := by
  have e := (wall_arc hz).mp onWall
  rw [circle_eq, normSq_apply] at e
  have pos : 0 < z.im := hz
  constructor <;> nlinarith [sq_pos_of_pos pos]

theorem walls_disjoint {i j : Wall} {z : ℂ} (hz : z ∈ upperHalf)
    (a : side i z = 0) (b : side j z = 0) : i = j := by
  have arc : side .arc z = 0 → 0 < z.re ∧ z.re < 1 := arc_position hz
  cases i <;> cases j <;> first | rfl | (simp only [side] at a b arc; grind)

theorem wall_is_side {i : Wall} {z : ℂ} (hz : z ∈ upperHalf)
    (e : side i z = 0) : z ∈ slitSide := by
  refine ⟨hz, ?_⟩
  cases i with
  | left => exact Or.inl e
  | right => exact Or.inr (Or.inl (sub_eq_zero.mp e).symm)
  | arc => exact Or.inr (Or.inr ((wall_arc hz).mp e))

theorem tile_iff (z : ℂ) : z ∈ tile ↔ z ∈ quadrilateral ∨ z ∈ slitSide := by
  constructor
  · rintro ⟨hz, pos⟩
    by_cases wall : ∃ i, side i z = 0
    · obtain ⟨i, e⟩ := wall
      exact Or.inr (wall_is_side hz e)
    have strict (i : Wall) : 0 < side i z := lt_of_le_of_ne (pos i)
      (fun e => wall ⟨i, e.symm⟩)
    refine Or.inl ⟨hz, strict .left, sub_pos.mp (strict .right), ?_⟩
    have e := strict .arc
    rw [arc_eq hz, div_pos_iff_of_pos_right (Complex.normSq_pos.mpr (upper_ne hz))] at e
    rw [circle_eq]
    linarith
  · rintro (⟨hz, hl, hr, hc⟩ | ⟨hz, hw⟩)
    · refine ⟨hz, ?_⟩
      intro i
      cases i with
      | left => exact hl.le
      | right => exact sub_nonneg.mpr hr.le
      | arc =>
        rw [arc_eq hz]
        exact div_nonneg (by rw [circle_eq] at hc; linarith) (normSq_nonneg _)
    · have hp : 0 < z.im := hz
      have hh : 0 ≤ z.re ∧ z.re ≤ 2 ∧ z.re ≤ normSq z := by
        rcases hw with e | e | e
        · rw [e]; exact ⟨le_rfl, by norm_num, normSq_nonneg _⟩
        · rw [normSq_apply, e]; constructor <;> [norm_num; constructor <;> nlinarith]
        · have p := arc_position hz ((wall_arc hz).mpr e)
          rw [circle_eq] at e
          exact ⟨p.1.le, by linarith, by linarith⟩
      refine ⟨hz, ?_⟩
      intro i
      cases i with
      | left => exact hh.1
      | right => exact sub_nonneg.mpr hh.2.1
      | arc => rw [arc_eq hz]; exact div_nonneg (sub_nonneg.mpr hh.2.2) (normSq_nonneg _)

end
end KiwiLean.R400.BEWallReflection
