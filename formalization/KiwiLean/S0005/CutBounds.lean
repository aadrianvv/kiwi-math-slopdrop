import KiwiLean.S0005.CutDip

/-! S0005. Euclidean displacement bounds for each phase of an excursion. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

variable {ε r x y a b : ℝ} {p : ℝ → ℂ}

theorem first_bounds (s : Scale ε r) (hp : Continuous p) (hz : p 0 = 0)
    (h : p ∈ block 0 (r^2) (pass (ε/r))) :
    (3*r ≤ (p (r^2)).re ∧ (p (r^2)).re ≤ 4*r) ∧
    ∀ t ∈ Icc 0 (r^2), -ε ≤ (p t).re ∧ -r ≤ (p t).im ∧ (p t).im ≤ r := by
  let q := piece 0 (r^2) p
  have K : q ∈ pass (ε/r) := h
  constructor
  · have E := congrArg Complex.re (piece_end p s.first)
    change _ = ((Real.sqrt (r^2-0):ℂ)*q 1).re at E
    simp [hz,Real.sqrt_sq s.rpos.le] at E
    have H : 3 ≤ (q 1).re ∧ (q 1).re ≤ 4 := K.1.1
    rw [E]
    constructor <;> nlinarith [s.rpos]
  intro t ht
  obtain ⟨u,hu,he⟩ := piece_value p s.first ht
  obtain ⟨U,V⟩ := pass_eval (piece_cont hp _ _) K hu
  rw [abs_le] at V
  change -_ ≤ (q u).re at U
  change -1 ≤ (q u).im ∧ (q u).im ≤ 1 at V
  change _ = (Real.sqrt (r^2-0):ℂ) * q u at he
  simp [hz,Real.sqrt_sq s.rpos.le] at he
  have J := mul_le_mul_of_nonneg_left U s.rpos.le
  rw [mul_neg,mul_div_cancel₀ _ s.rpos.ne'] at J
  rw [he]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,add_zero]
  exact ⟨J,by nlinarith [s.rpos],by nlinarith [s.rpos]⟩

private theorem tube_range {u v t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : |v - u*t| ≤ 1/10) :
    (min 0 u-1/10)*r ≤ r*v ∧ r*v ≤ (max 0 u+1/10)*r := by
  rw [abs_le] at hv
  have H : min 0 u ≤ u*t ∧ u*t ≤ max 0 u := by
    rcases le_total 0 u with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact ⟨mul_nonneg h ht.1,mul_le_of_le_one_right h ht.2⟩
    rw [min_eq_right h,max_eq_left h]
    constructor <;> nlinarith [ht.1,ht.2]
  constructor <;> nlinarith

theorem tube_bounds (hr : 0 < r) (he : b-a = r^2) (hp : Continuous p)
    (h : p ∈ block a b (tube x y (1/10))) :
    ((x-1/10)*r ≤ (p b).re - (p a).re ∧ (p b).re - (p a).re ≤ (x+1/10)*r ∧
      (y-1/10)*r ≤ (p b).im - (p a).im ∧ (p b).im - (p a).im ≤ (y+1/10)*r) ∧
    ∀ t ∈ Icc a b, (min 0 x-1/10)*r ≤ (p t).re - (p a).re ∧
      (p t).re - (p a).re ≤ (max 0 x+1/10)*r ∧
      (min 0 y-1/10)*r ≤ (p t).im - (p a).im ∧
      (p t).im - (p a).im ≤ (max 0 y+1/10)*r := by
  have hab : a < b := sub_pos.mp (he.symm ▸ sq_pos_of_pos hr)
  have K := fun {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) =>
    tube_criterion (piece_cont hp a b) (show piece a b p ∈ tube x y (1/10) from h) ht
  constructor
  · have E := piece_end p hab
    rw [he,Real.sqrt_sq hr.le] at E
    have G := K (t:=1) ⟨zero_le_one,le_rfl⟩
    simp only [mul_one,abs_le] at G
    rw [←Complex.sub_re,←Complex.sub_im,E]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,add_zero]
    obtain ⟨⟨g₁,g₂⟩,g₃,g₄⟩ := G
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  intro t ht
  obtain ⟨u,hu,E⟩ := piece_value p hab ht
  rw [he,Real.sqrt_sq hr.le] at E
  obtain ⟨G,H⟩ := K hu
  rw [←Complex.sub_re,←Complex.sub_im,E]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,add_zero]
  exact ⟨(tube_range hr hu G).1,(tube_range hr hu G).2,tube_range hr hu H⟩

theorem last_bounds (s : Scale ε r) (hp : Continuous p) (h : p ∈ block (4*r^2) 1 (pass (r/10))) :
    2 ≤ (p 1).re - (p (4*r^2)).re ∧
    ∀ t ∈ Icc (4*r^2) 1, -(r/10) ≤ (p t).re - (p (4*r^2)).re ∧
      -1 ≤ (p t).im - (p (4*r^2)).im ∧ (p t).im - (p (4*r^2)).im ≤ 1 := by
  have K : piece (4*r^2) 1 p ∈ pass (r/10) := h
  constructor
  · rw [←Complex.sub_re,piece_end p s.last]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have H : 3 ≤ (piece (4*r^2) 1 p 1).re := K.1.1.1
    nlinarith [s.tail]
  intro t ht
  obtain ⟨u,hu,E⟩ := piece_value p s.last ht
  obtain ⟨U,V⟩ := pass_eval (piece_cont hp _ _) K hu
  rw [abs_le] at V
  rw [←Complex.sub_re,←Complex.sub_im,E]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,add_zero]
  have hi := Scale.top (r:=r)
  refine ⟨?_,?_,?_⟩ <;> nlinarith [s.tail,s.rpos]

#print axioms tube_bounds
end KiwiLean.S0005.Cut
