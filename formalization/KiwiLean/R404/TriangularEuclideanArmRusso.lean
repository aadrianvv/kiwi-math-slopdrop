import KiwiLean.R404.FiniteBernoulliRusso
import KiwiLean.R404.TriangularFreshTrialProbability
import KiwiLean.R404.TriangularOffCenterArm

/-! Margulis–Russo for the actual equilateral-disk arm event of R404 (4).
Only the geometric estimate on the sum of pivotal probabilities remains
external to the probability-difference lemma. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm

def euclideanRussoDisk (r : ℝ) : Set Site := {s | euclideanRadius s < r+1}

def euclideanRussoEvent (r : ℝ) : Set (euclideanRussoDisk r → Bool) :=
  {bits | ∃ y, r ≤ euclideanRadius y ∧ euclideanRadius y < r+1 ∧
    Walk (localOpenSites (euclideanRussoDisk r) bits) 0 y}

theorem euclideanRussoEvent_increasing (r : ℝ) : IncreasingColors (euclideanRussoEvent r) := by
  rintro old new ⟨y,hy₁,hy₂,hw⟩ h
  exact ⟨y,hy₁,hy₂,hw.mono (localOpenSites_mono h)⟩

theorem euclideanRussoEvent_preimage {r : ℝ} (hr : 0 < r) :
    readColors (euclideanRussoDisk r) ⁻¹' euclideanRussoEvent r = {ω | EuclideanArm r ω} := by
  ext ω
  change (∃ y, r ≤ euclideanRadius y ∧ euclideanRadius y < r+1 ∧
    Walk (localOpenSites (euclideanRussoDisk r) (readColors _ ω)) 0 y) ↔ _
  rw [localOpenSites_read]
  exact (euclideanArm_iff_bounded_first_exit hr).symm

theorem euclideanArmProb_eq_finite {r : ℝ} (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1) :
    euclideanArmProb p r = (colorsOnLaw (euclideanRussoDisk r) p).real (euclideanRussoEvent r) := by
  unfold euclideanArmProb
  rw [← euclideanRussoEvent_preimage hr]
  let _ : Finite (euclideanRussoDisk r) := (finite_euclideanDisk (r+1)).to_subtype
  rw [← map_measureReal_apply (measurePreserving_readColors _ p).measurable
    (Set.to_countable _).measurableSet, (measurePreserving_readColors _ p).map_eq]

theorem euclideanArm_pivotal_bound {r C : ℝ} (hr : 0 < r)
    (u v : Set.Icc (0 : ℝ) 1) (uv : (u : ℝ) < (v : ℝ))
    (hC : letI : Fintype (euclideanRussoDisk r) := (finite_euclideanDisk (r+1)).fintype
      ∀ p : Set.Icc (0 : ℝ) 1, (p : ℝ) ∈ Set.Ioo (u : ℝ) (v : ℝ) →
        (∑ i : euclideanRussoDisk r,
          (colorsOnLaw (euclideanRussoDisk r) p).real (pivotal (euclideanRussoEvent r) i)) ≤ C) :
    |euclideanArmProb v r - euclideanArmProb u r| ≤ ((v : ℝ)-(u : ℝ)) * C := by
  let _ : Fintype (euclideanRussoDisk r) := (finite_euclideanDisk (r+1)).fintype
  obtain ⟨p,hp,e⟩ := finiteColorLaw_diff_russo _ (euclideanRussoEvent_increasing r) u v uv
  have hn : 0 ≤ ∑ i : euclideanRussoDisk r, (finiteColorLaw p).real
      (pivotal (euclideanRussoEvent r) i) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  rw [euclideanArmProb_eq_finite hr v, euclideanArmProb_eq_finite hr u]
  change |(finiteColorLaw v).real (euclideanRussoEvent r) -
    (finiteColorLaw u).real (euclideanRussoEvent r)| ≤ _
  rw [e, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr uv.le) hn)]
  exact mul_le_mul_of_nonneg_left (hC p hp) (sub_nonneg.mpr uv.le)

#print axioms euclideanArm_pivotal_bound

end KiwiLean.R404.Triangular
