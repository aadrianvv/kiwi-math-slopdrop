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

/-- The probability difference estimate works on either side of criticality. -/
theorem euclideanArm_pivotal_bound_abs {r C : ℝ} (hr : 0 < r)
    (u v : Set.Icc (0 : ℝ) 1)
    (hC : letI : Fintype (euclideanRussoDisk r) := (finite_euclideanDisk (r+1)).fintype
      ∀ p : Set.Icc (0 : ℝ) 1, (p : ℝ) ∈ Set.Ioo (min (u : ℝ) (v : ℝ)) (max (u : ℝ) (v : ℝ)) →
        (∑ i : euclideanRussoDisk r,
          (colorsOnLaw (euclideanRussoDisk r) p).real (pivotal (euclideanRussoEvent r) i)) ≤ C) :
    |euclideanArmProb v r - euclideanArmProb u r| ≤ |(v : ℝ)-(u : ℝ)| * C := by
  rcases lt_trichotomy (u : ℝ) (v : ℝ) with h | h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact euclideanArm_pivotal_bound hr u v h fun p hp ↦
      hC p (by simpa only [min_eq_left h.le,max_eq_right h.le] using hp)
  · have eq : u = v := Subtype.ext h
    simp [eq]
  · rw [abs_sub_comm (euclideanArmProb v r), abs_sub_comm (v : ℝ),
      abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact euclideanArm_pivotal_bound hr v u h fun p hp ↦
      hC p (by simpa only [min_eq_right h.le,max_eq_left h.le] using hp)

/-- The actual finite Russo estimate yields the centered-source bound (4).
The rate along the parameter sequence and the geometric sum of pivotal
probabilities are inputs. -/
theorem microscopicArm_from_pivotal_geometry {c η b Λ K : ℝ} (disk : DiskPrefactor c η)
    (hb : 0 < b) (hK : 0 ≤ K) (p : ℝ → Set.Icc (0 : ℝ) 1)
    (hparam : ∀ᶠ R : ℝ in atTop, |(p R : ℝ) - (critical : ℝ)| ≤ Λ * R ^ (-(3/4 : ℝ)))
    (hsum : ∀ᶠ R : ℝ in atTop, letI : Fintype (euclideanRussoDisk (b * R)) :=
        (finite_euclideanDisk (b * R + 1)).fintype
      ∀ q : Set.Icc (0 : ℝ) 1,
        (q : ℝ) ∈ Set.Ioo (min (critical : ℝ) (p R : ℝ)) (max (critical : ℝ) (p R : ℝ)) →
        (∑ i : euclideanRussoDisk (b * R), (colorsOnLaw (euclideanRussoDisk (b * R)) q).real
          (pivotal (euclideanRussoEvent (b * R)) i)) ≤ K * (b * R) ^ (3/4 - armExponent)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      |(b * R) ^ armExponent * euclideanArmProb (p R) (b * R) - c| ≤
        (Λ * K) * b ^ (3/4 : ℝ) + C * (b * R)^(-η) := by
  apply microscopicArm_from_disk disk hb p
  filter_upwards [hparam, hsum, eventually_gt_atTop (0 : ℝ)] with R hp hs hR
  rw [← criticalArmProb_eq]
  have hr := mul_pos hb hR
  apply (euclideanArm_pivotal_bound_abs hr critical (p R) hs).trans
  apply (mul_le_mul_of_nonneg_right hp (mul_nonneg hK (Real.rpow_nonneg hr.le _))).trans
  have hex : R^(-(3/4 : ℝ)) * (b * R)^(3/4-armExponent) =
      b^(3/4 : ℝ) * (b * R)^(-armExponent) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.mul_rpow hb.le hR.le]
    have h := Real.rpow_add hR (-(3/4 : ℝ)) (3/4 : ℝ)
    rw [neg_add_cancel, Real.rpow_zero] at h
    calc
      _ = (R^(-(3/4 : ℝ)) * R^(3/4 : ℝ)) * (b^(3/4 : ℝ) * (b*R)^(-armExponent)) := by ring
      _ = _ := by rw [← h, one_mul]
  calc
    _ = (Λ*K) * (R^(-(3/4 : ℝ)) * (b * R)^(3/4-armExponent)) := by ring
    _ ≤ _ := by rw [hex]; ring_nf; exact le_rfl

#print axioms microscopicArm_from_pivotal_geometry

end KiwiLean.R404.Triangular
