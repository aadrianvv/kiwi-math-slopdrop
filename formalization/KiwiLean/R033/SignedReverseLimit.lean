import KiwiLean.R033.ReverseObservation

/-! Any weak limit of reversed physical observations has good suffixes
with probability arbitrarily close to one. The constants are simultaneous
over cuts, walls and candidate limits. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem signed_reverse_limit (F : FBM.{0} (1/2)) {ε : ℝ} (ep : 0 < ε) :
    ∃ J D : ℝ, 0 ≤ J ∧ 0 ≤ D ∧
    ∀ {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
      [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
      {P : ℕ → ProbabilityMeasure Y} {μ : ProbabilityMeasure Y},
    Tendsto P atTop (𝓝 μ) → ∀ (s hi : ℝ) (f : ℝ → ℝ) (y : Y → ℝ → ℝ),
    (∀ t, Continuous (fun z => y z t)) →
    (∀ w : ℝ, 0 ≤ w → ∀ᶠ k in atTop, Nonempty (ReverseObservation F (P k) s f y w)) →
    let G := {z | goodReverseSuffix s hi J D (1/2) f (y z)}
    MeasurableSet G ∧ (μ : Measure Y).real Gᶜ ≤ ε := by
  obtain ⟨C,L,cp,lp,price⟩ := signed_reverse_tests F
  let D := 1 + 2*C/ε
  let δ := min 1 (ε/(2*(L+1)))
  have dp : 0 < D := by unfold D; positivity
  have pos : 0 < δ := by unfold δ; positivity
  have cd : C/D ≤ ε/2 := by
    apply (div_le_iff₀ dp).mpr
    unfold D
    field_simp
    linarith
  have ld : L*δ ≤ ε/2 := by
    have B := (le_div_iff₀ (by positivity : 0 < 2*(L+1))).mp
      (show δ ≤ ε/(2*(L+1)) from min_le_right _ _)
    linarith only [B,pos]
  obtain ⟨J,jp,U⟩ := price dp pos (min_le_left _ _)
  refine ⟨J,D,jp,dp.le,?_⟩
  intro Y ms top op outer P μ weak s hi f y cy obs
  let G := {z | goodReverseSuffix s hi J D (1/2) f (y z)}
  have me (n) := (reverseTests_closed s hi J D f y cy n).measurableSet
  have mg : MeasurableSet G := by
    unfold G
    rw [← reverseTests_exhaust]
    exact MeasurableSet.iInter me
  refine ⟨mg,?_⟩
  have mass (n : ℕ) : ∀ᶠ k in atTop, ENNReal.ofReal (1-ε) ≤
      (P k : Measure Y) (reverseTests s hi J D f y n) := by
    filter_upwards [obs (J+n) (by positivity)] with k hk
    obtain ⟨O⟩ := hk
    have inside : Icc (cutClock O.K-J-n) (cutClock O.K) ⊆ O.S := by
      rw [sub_sub]
      exact O.inside
    let b := cutClock O.K-s
    let A := physicalSignedEvent F O.h O.S O.g O.g
    let x := fun z : DyadicWorld F =>
      physicalHalfRead F O.h (fun i => cutSign O.sg (z i).1) (cutClock O.K) false
    have bound := U O.W O.ind O.noise O.h2 O.S O.ne O.band O.g O.cg O.gp O.sg O.K n (hi+b) inside
    have sub : A ∩ O.project ⁻¹' (reverseTests s hi J D f y n)ᶜ ⊆
        A ∩ (reverseTests (cutClock O.K) (hi+b) J D O.g x n)ᶜ := by
      intro z hz
      refine ⟨hz.1,fun h => hz.2 ?_⟩
      apply reverseTests_translate y x (O.project z) z s hi J D b n f O.g (O.read z) O.wall
      rw [show s+b = cutClock O.K by unfold b; ring]
      exact h
    have cost : (P k : Measure Y).real (reverseTests s hi J D f y n)ᶜ ≤ C/D+L*δ := by
      rw [O.law _ (me n).compl]
      exact (div_le_div_of_nonneg_right (measureReal_mono sub) measureReal_nonneg).trans bound
    rw [measureReal_compl (me n),probReal_univ] at cost
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    exact sub_le_comm.mp (cost.trans (by linarith only [cd,ld]))
  have B := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    (reverseTests_limit weak s hi J D f y cy _ mass)
  rw [measureReal_compl mg,probReal_univ]
  exact sub_le_comm.mp B

#print axioms signed_reverse_limit
end KiwiLean.R033
