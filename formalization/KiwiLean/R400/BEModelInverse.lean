import KiwiLean.R400.BEClosedInverse
import KiwiLean.R400.FixedMuDomain

/-!
# Transferring the finite side correspondence to the model domain

Doubling identifies the closed part of the upper model with the
finite quadrilateral and its three walls, including the bottom seam.
The puncture at 0 is excluded, as in the barrier argument.
-/

namespace KiwiLean.R400.BEModelInverse

open Complex Set BEClosedInverse FixedMuBarrier FixedMuDomain
open ReflectedSlit BEFiniteFrontier BECompactQuadrilateral BECuspCharts UpperExtremal
open scoped ComplexConjugate

theorem inv_conj (z : ℂ) : (involution (conj z)).re = (involution z).re := by
  simp [involution_re]

theorem closed_conj : MapsTo conj closedModel closedModel := by
  intro z hz
  exact ⟨by simpa using hz.1, by simpa using hz.2.1, by simpa using hz.2.2.1,
    by rw [inv_conj]; exact hz.2.2.2⟩

theorem model_conj : MapsTo conj modelDomain modelDomain := by
  intro z hz
  exact ⟨by simpa using hz.1, by simpa using hz.2.1, by simpa using hz.2.2.1,
    by rw [inv_conj]; exact hz.2.2.2⟩

private theorem twice_re (z : ℂ) : (2*z).re = 2*z.re := by simp [mul_re]
private theorem twice_im (z : ℂ) : (2*z).im = 2*z.im := by simp [mul_im]

private theorem circle (z : ℂ) :
    normSq (2*z-1/2) = 4*normSq z - 2*z.re + 1/4 := by
  simp only [normSq_apply, sub_re, sub_im, show (1/2 : ℂ).re = 1/2 by norm_num,
    show (1/2 : ℂ).im = 0 by norm_num, twice_re, twice_im]
  ring

theorem double_closed {z : ℂ} (hz : z ∈ closedModel) (hu : 0 ≤ z.im) :
    2*z ∈ closedEpigraph := by
  have inv := hz.2.2.2
  rw [involution_re, div_le_iff₀ (mul_pos (by norm_num) (normSq_pos.mpr hz.1)),
    normSq_apply] at inv
  change 0 ≤ (2*z).re ∧ (2*z).re ≤ 2 ∧ lowerHeight (2*z).re ≤ (2*z).im
  rw [lowerHeight, Real.sqrt_le_iff, twice_re, twice_im]
  exact ⟨by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith, by nlinarith⟩

theorem double_open {z : ℂ} (hz : z ∈ modelDomain) (hu : 0 < z.im) :
    2*z ∈ quadrilateral := by
  have inv := hz.2.2.2
  rw [involution_re, div_lt_iff₀ (mul_pos (by norm_num) (normSq_pos.mpr hz.1))] at inv
  change 0 < (2*z).im ∧ 0 < (2*z).re ∧ (2*z).re < 2 ∧ 1/4 < normSq (2*z-1/2)
  rw [circle, twice_re, twice_im]
  exact ⟨by linarith, by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith⟩

theorem model_real {x : ℝ} (lo : 1/2 < x) (hi : x < 1) : (x:ℂ) ∈ modelDomain := by
  have pos : 0 < x := by linarith
  refine ⟨ofReal_ne_zero.mpr pos.ne', pos, hi, ?_⟩
  rw [involution_re, normSq_ofReal, ofReal_re, div_lt_iff₀ (by positivity)]
  nlinarith

variable {a : ℝ} {φ : NormalizedQuadrilateral a} {G : ℂ → ℂ}
  (d : Data a φ G)

include d in
private theorem real_pre {w : ℂ} (hw : w ∈ closedEpigraph) (out : w ∉ quadrilateral) :
    (G w).im = 0 ∧ φ.chart ((G w).re:ℂ) = w := by
  have ge : 0 ≤ (G w).im := d.toUpper hw
  have real : (G w).im = 0 := by
    apply le_antisymm _ ge
    by_contra! h
    exact out ((d.proj w hw) ▸ φ.mapsQuadrilateral h)
  exact ⟨real, by rw [show ((G w).re:ℂ) = G w from Complex.ext rfl real.symm, d.proj _ hw]⟩

include d in
theorem base_pre {z : ℂ} (hz : z ∈ closedModel) (h : z.im = 0) :
    (G (2*z)).im = 0 ∧ -1 ≤ (G (2*z)).re ∧ (G (2*z)).re ≤ 1 := by
  have real : (2*z).im = 0 := by rw [twice_im, h, mul_zero]
  have out : 2*z ∉ quadrilateral := fun p => p.1.ne real.symm
  obtain ⟨r, p⟩ := real_pre d (double_closed hz h.ge) out
  let s := (G (2*z)).re
  have noSide : φ.chart (s:ℂ) ∉ slitSide := by
    rw [show φ.chart (s:ℂ) = _ from p]
    exact fun m => m.1.ne real.symm
  refine ⟨r, ?_, ?_⟩
  · by_contra! hlt
    rcases lt_trichotomy s (-a) with l | e | g
    · exact noSide (d.left _ l).1
    · have eq : φ.chart (s:ℂ) = 2*z := p
      rw [e, d.cusp] at eq
      exact mul_ne_zero (by norm_num) hz.1 eq.symm
    · exact noSide (d.round _ g hlt).1
  · by_contra! hgt
    exact noSide (d.right _ hgt).1

include d in
theorem slit_pre {z : ℂ} (hz : z ∈ modelDomain) (h : 0 ≤ z.im) :
    G (2*z) ∈ doubleSlit := by
  rcases h.eq_or_lt with real | pos
  · obtain ⟨r, lo, hi⟩ := base_pre d (model_subset_closed hz) real.symm
    have pr := (real_pre d (double_closed (model_subset_closed hz) h) (by
      intro bad
      have m := bad.1
      rw [twice_im, ← real] at m
      linarith)).2
    right
    constructor
    · apply lt_of_le_of_ne lo
      intro e
      rw [← e, d.tip] at pr
      have eq := congrArg Complex.re pr
      rw [twice_re, one_re] at eq
      have inv := hz.2.2.2
      rw [involution_re, div_lt_iff₀ (mul_pos (by norm_num) (normSq_pos.mpr hz.1)),
        normSq_apply, ← real] at inv
      nlinarith
    · apply lt_of_le_of_ne hi
      intro e
      rw [e, d.corner] at pr
      have eq := congrArg Complex.re pr
      rw [twice_re, show (2:ℂ).re = 2 by norm_num] at eq
      linarith [hz.2.2.1]
  · exact Or.inl (ne_of_gt (show 0 < (G (2*z)).im from d.inside (double_open hz pos)))

include d in
theorem wall_pre {z : ℂ} (hz : z ∈ closedModel) (h : 0 ≤ z.im)
    (edge : z.re = 0 ∨ z.re = 1 ∨ (involution z).re = 1) :
    let u := G (2*z)
    u.im = 0 ∧ 1 ≤ |u.re| ∧ u.re ≠ -a ∧ (z.re = 0 ↔ u.re < -a) := by
  have out : 2*z ∉ quadrilateral := by
    rintro ⟨_, l, r, c⟩
    rw [twice_re] at l r
    rw [circle] at c
    rcases edge with eq | eq | eq
    · linarith
    · linarith
    · rw [involution_re, div_eq_iff (mul_pos (by norm_num) (normSq_pos.mpr hz.1)).ne'] at eq
      linarith
  obtain ⟨real, pr⟩ := real_pre d (double_closed hz h) out
  let s := (G (2*z)).re
  change φ.chart (s:ℂ) = 2*z at pr
  have ne : s ≠ -a := by
    intro eq
    rw [eq, d.cusp] at pr
    exact mul_ne_zero (by norm_num) hz.1 pr.symm
  have large : 1 ≤ |s| := by
    by_contra! hsmall
    obtain ⟨lo, hi⟩ := abs_lt.mp hsmall
    obtain ⟨im, l, r⟩ := d.base _ lo hi
    rw [pr, twice_re] at l r
    rw [pr, twice_im] at im
    rcases edge with eq | eq | eq
    · linarith
    · linarith
    · rw [involution_re, div_eq_iff (mul_pos (by norm_num) (normSq_pos.mpr hz.1)).ne',
        normSq_apply] at eq
      nlinarith [mul_pos (show 0 < z.re by linarith) (show 0 < 2*z.re-1 by linarith)]
  refine ⟨real, large, ne, ?_⟩
  change z.re = 0 ↔ s < -a
  constructor
  · intro l
    by_contra! contra
    have hi := lt_of_le_of_ne contra ne.symm
    have zero : (φ.chart (s:ℂ)).re = 0 := by rw [pr, twice_re, l, mul_zero]
    rcases lt_trichotomy s (-1) with lt | eq | gt
    · obtain ⟨side, arc⟩ := d.round _ hi lt
      have im := side.1
      rw [normSq_apply, sub_re, sub_im, zero, show (1/2:ℂ).re = 1/2 by norm_num,
        show (1/2:ℂ).im = 0 by norm_num] at arc
      nlinarith
    · rw [eq, d.tip, one_re] at zero
      exact one_ne_zero zero
    · rcases lt_trichotomy s 1 with lt | eq | gt'
      · linarith [(d.base _ gt lt).2.1]
      · rw [eq, d.corner, show (2:ℂ).re = 2 by norm_num] at zero
        norm_num at zero
      · linarith [(d.right _ gt').2]
  · intro low
    have eq := (d.left _ low).2
    rw [pr, twice_re] at eq
    linarith

end KiwiLean.R400.BEModelInverse
