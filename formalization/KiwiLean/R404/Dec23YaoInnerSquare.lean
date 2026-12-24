import KiwiLean.R404.Dec23ClockSquareCore

/-! Site-center and boundary-tile geometry at the literal Cartesian unit square.
This distinguishes the actual square from an axial lattice-basis rhombus. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Yao
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Clock
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Classical Topology

theorem center_re (s : Site) : (center s).re = (s.1 : ℝ) + (s.2 : ℝ)/2 := rfl

theorem center_im (s : Site) : (center s).im = Real.sqrt 3 * (s.2 : ℝ)/2 := rfl

/-- The actual closed Cartesian square contains exactly the central site
and its six adjacent sites. No shape equivalence is assumed. -/
theorem inner_square_sites (s : Site) : square (center s) ≤ 1 ↔ s = 0 ∨ ∃ i : Fin 6, s = neighbor i := by
  constructor
  · intro h
    have re := abs_le.mp ((le_max_left |(center s).re| |(center s).im|).trans h)
    have im := abs_le.mp ((le_max_right |(center s).re| |(center s).im|).trans h)
    rw [center_re] at re
    rw [center_im] at im
    have rt : (1:ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have blo : (-2:ℝ) < (s.2:ℝ) := by
      by_contra! hbad
      have H := mul_le_mul_of_nonneg_left hbad (Real.sqrt_nonneg (3:ℝ))
      nlinarith only [H,im.1,rt]
    have bhi : (s.2:ℝ) < 2 := by
      by_contra! hbad
      have H := mul_le_mul_of_nonneg_left hbad (Real.sqrt_nonneg (3:ℝ))
      nlinarith only [H,im.2,rt]
    have bl : (-2:ℤ) < s.2 := by exact_mod_cast blo
    have bh : s.2 < 2 := by exact_mod_cast bhi
    have bre : s.2 = -1 ∨ s.2 = 0 ∨ s.2 = 1 := by omega
    obtain ⟨a,b⟩ := s
    simp only at re bl bh bre ⊢
    rcases bre with rfl|rfl|rfl
    · have lo : (-1:ℝ) < (a:ℝ) := by norm_num at re; linarith only [re.1]
      have hi : (a:ℝ) < 2 := by linarith only [re.2]
      have lo' : (-1:ℤ) < a := by exact_mod_cast lo
      have hi' : a < 2 := by exact_mod_cast hi
      have av : a=0 ∨ a=1 := by omega
      rcases av with rfl|rfl
      · exact Or.inr ⟨4,rfl⟩
      · exact Or.inr ⟨5,rfl⟩
    · have lo : (-1:ℝ) ≤ (a:ℝ) := by norm_num at re; exact re.1
      have hi : (a:ℝ) ≤ 1 := by norm_num at re; exact re.2
      have lo' : (-1:ℤ) ≤ a := by exact_mod_cast lo
      have hi' : a ≤ 1 := by exact_mod_cast hi
      have av : a = -1 ∨ a=0 ∨ a=1 := by omega
      rcases av with rfl|rfl|rfl
      · exact Or.inr ⟨3,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨0,rfl⟩
    · have lo : (-2:ℝ) < (a:ℝ) := by norm_num at re; linarith only [re.1]
      have hi : (a:ℝ) < 1 := by linarith only [re.2]
      have lo' : (-2:ℤ) < a := by exact_mod_cast lo
      have hi' : a < 1 := by exact_mod_cast hi
      have av : a = -1 ∨ a=0 := by omega
      rcases av with rfl|rfl
      · exact Or.inr ⟨2,rfl⟩
      · exact Or.inr ⟨1,rfl⟩
  · rintro (rfl|⟨i,rfl⟩)
    · rw [show center 0=0 from norm_eq_zero.mp ((center_norm 0).trans euclideanRadius_zero)]
      norm_num [square]
    · exact (square_le_norm _).trans ((center_norm _).trans_le (neighbor_near i))

#print axioms inner_square_sites
end KiwiLean.R404.Triangular.Yao
