import KiwiLean.R404.TriangularEuclideanDisk
/-! The two physical radii differ by fixed factors. A single shared lattice
inequality is used by both the shortcut and pivotal branches (previously
they exported the same constant from disjoint modules). -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular

theorem euclideanRadius_le_two_siteRadius (s : Site) :
    euclideanRadius s ≤ 2*(siteRadius s:ℝ) := by
  let a := (s.1 : ℝ)
  let b := (s.2 : ℝ)
  let m := (siteRadius s : ℝ)
  have hc (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun q : ℤ => (q:ℝ)) (Int.natCast_natAbs z)
  have ha : |a| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_left s.1.natAbs s.2.natAbs)
  have hb : |b| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_right s.1.natAbs s.2.natAbs)
  have hm : 0 ≤ m := by positivity
  have ha₂ := (sq_le_sq₀ (abs_nonneg a) hm).2 ha
  have hb₂ := (sq_le_sq₀ (abs_nonneg b) hm).2 hb
  rw [sq_abs] at ha₂ hb₂
  have hab : a*b ≤ m*m := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hm)
  have he : euclideanRadius s ^ 2 = a^2+a*b+b^2 := euclideanRadius_sq s
  exact (sq_le_sq₀ (show 0 ≤ euclideanRadius s from norm_nonneg _) (by positivity)).mp
    (by nlinarith only [ha₂,hb₂,hab,he,sq_nonneg m])

/-- The box arm is sandwiched between the two Euclidean arms, for every
Bernoulli parameter, including 0 and 1, and every positive integer scale. -/
theorem box_arm_sandwich (p : Set.Icc (0:ℝ) 1) {L:ℕ} (hL:0<L) :
    (siteLaw p).real {ω | EuclideanArm (2*(L:ℝ)) ω} ≤
      (siteLaw p).real {ω | (L:ℝ≥0∞) ≤ clusterRadius ω} ∧
    (siteLaw p).real {ω | (L:ℝ≥0∞) ≤ clusterRadius ω} ≤
      (siteLaw p).real {ω | EuclideanArm ((L:ℝ)/2) ω} := by
  constructor
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨x,hx,far⟩
    have le : (L:ℝ) ≤ siteRadius x := by linarith only [far,euclideanRadius_le_two_siteRadius x]
    have nat : L ≤ siteRadius x := by exact_mod_cast le
    exact (show (L:ℝ≥0∞) ≤ (siteRadius x:ℝ≥0∞) by exact_mod_cast nat).trans (siteRadius_le_clusterRadius hx)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hw
    obtain ⟨x,hx,walk⟩ := (le_clusterRadius_iff_hitsLayer hL).mp hw
    refine ⟨x,mem_originCluster_iff_walk.mpr (walk.mono inter_subset_left),?_⟩
    have dist := latticeRadius_le_twice_euclidean x
    rw [hx] at dist
    linarith

#print axioms euclideanRadius_le_two_siteRadius
#print axioms box_arm_sandwich
end KiwiLean.R404.Triangular
