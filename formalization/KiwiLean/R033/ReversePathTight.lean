import KiwiLean.R033.ReversePathCompact
import KiwiLean.R033.PhysicalPathObservation
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compact containment for actual shifted low-frequency paths conditioned
on both signs. The height bound is relative to the rare event on the
physical dyadic world and is uniform in the window and both walls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology

theorem reverse_modulus_of_cut (F : FBM (1/2)) (h : ℕ) (e : ℕ → F.Ω) (c s : ℝ)
    {D : ℝ} (hd : physicalCutHeight F h e c ≤ D) :
    (fun t => physicalHalfRead F h e c false (t+(c-s))) ∈ reverseModulusSet s D := by
  refine ⟨?_,?_⟩
  · have H := (physical_split_clock F h e c).2.1 c le_rfl
    simp only [sub_self,neg_zero,zero_div,exp_zero,mul_one] at H
    dsimp only
    rw [show s + (c-s) = c by ring]
    exact H.trans hd
  intro l x t lx lt
  exact (reverse_half_modulus F h e c s lx lt).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (reverseMod_pos _ _).le) (abs_nonneg _))

theorem reverse_path_price (F : FBM.{0} (1/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : ProbabilityMeasure C(ℝ,ℝ)} {s w : ℝ} {f : ℝ → ℝ},
    ReverseObservation F P s f (fun y t => y t) w → ∀ {D : ℝ}, 0 < D →
      (P : Measure C(ℝ,ℝ)).real (reversePathCompact s D)ᶜ ≤ C/D := by
  obtain ⟨C,cn,U⟩ := physical_cut_posterior F
  refine ⟨C,cn,?_⟩
  intro P s w f O D dp
  let A := physicalSignedEvent F O.h O.S O.g O.g
  let e := fun (z : DyadicWorld F) i => cutSign O.sg (z i).1
  let H := fun z => physicalCutHeight F O.h (e z) (cutClock O.K)
  have hn (z) : 0 ≤ H z := cutHeight_nonneg _ _ _ _ (fun i _ =>
    mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg ..))
  have ma : MeasurableSet A := physical_signed_meas F O.h O.S O.ne O.cg O.cg
  have B := U O.W O.ind O.noise O.h O.h2 O.S O.ne O.band O.g O.g O.cg O.cg O.gp O.gp O.sg O.K
  have price := mul_meas_ge_le_integral_of_nonneg (μ := O.W.restrict A) (f := H)
    (ae_of_all _ hn) B.1.integrableOn D
  rw [measureReal_restrict_apply' ma,inter_comm] at price
  have incl : A ∩ O.project ⁻¹' (reversePathCompact s D)ᶜ ⊆ A ∩ {z | D ≤ H z} := by
    intro z hz
    refine ⟨hz.1,?_⟩
    change D ≤ H z
    by_contra! h
    apply hz.2
    change (fun t => O.project z t) ∈ reverseModulusSet s D
    rw [funext (O.read z)]
    exact reverse_modulus_of_cut F _ (e z) _ s h.le
  rw [O.law _ (reverse_path_compact s dp).isClosed.measurableSet.compl]
  refine (div_le_div_of_nonneg_right (measureReal_mono incl) measureReal_nonneg).trans ?_
  apply (le_div_iff₀ dp).mpr
  calc
    _ = D * O.W.real (A ∩ {z | D ≤ H z}) / O.W.real A := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right price measureReal_nonneg).trans B.2

theorem reverse_path_tight (F : FBM.{0} (1/2)) (s : ℝ) :
    IsTightMeasureSet {μ : Measure C(ℝ,ℝ) | ∃ P : ProbabilityMeasure C(ℝ,ℝ),
      (∃ (f : ℝ → ℝ) (w : ℝ), Nonempty (ReverseObservation F P s f (fun y t => y t) w)) ∧
      (P : Measure C(ℝ,ℝ)) = μ} := by
  obtain ⟨C,cn,U⟩ := reverse_path_price F
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε ep
  obtain ⟨δ,dp,de⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ep
  have d : 0 < (δ:ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp dp)
  let D := 1 + C/δ
  have big : 0 < D := by unfold D; positivity
  have small : C/D ≤ δ := by
    apply (div_le_iff₀ big).mpr
    unfold D
    field_simp
    linarith
  refine ⟨reversePathCompact s D,reverse_path_compact s big,?_⟩
  rintro _ ⟨P,⟨f,w,⟨O⟩⟩,rfl⟩
  apply le_trans _ de.le
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
    ((U O big).trans small)

#print axioms reverse_path_tight
end KiwiLean.R033
