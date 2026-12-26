import KiwiLean.R033.ReverseObservation

/-! A uniform gap at the remote end of a finite observation, including
the fractional last interval. Only the width of the retained observation
has to increase. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem reverse_far_gap (F : FBM.{0} (1/2)) {ε : ℝ} (ep : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] {s w : ℝ} {f : ℝ → ℝ} {y : Y → ℝ → ℝ}
    {P : ProbabilityMeasure Y}, R ≤ w → (∀ t, Continuous (fun z => y z t)) →
    ReverseObservation F P s f y w →
    (P : Measure Y).real {z | ∀ t ∈ Icc (s-w) (s-R), y z t ≤ f t - exp ((t-s)/2)}ᶜ ≤ ε := by
  obtain ⟨C,L,cp,lp,price⟩ := signed_reverse_tests_after F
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
  obtain ⟨j,jp,U⟩ := price dp pos (min_le_left _ _)
  refine ⟨j+1,by positivity,?_⟩
  intro Y ms top op s w f y P wide cy O
  let n := ⌊w-j⌋₊
  let J := w-n
  have jl : j ≤ J := by unfold J n; linarith [Nat.floor_le (show 0 ≤ w-j by linarith)]
  have ju : J ≤ j+1 := by unfold J n; linarith [Nat.lt_floor_add_one (w-j)]
  let hi := s+1
  have me := (reverseTests_closed s hi J D f y cy n).measurableSet
  have inside : Icc (cutClock O.K-J-n) (cutClock O.K) ⊆ O.S := by
    rw [sub_sub,show J+(n:ℝ) = w by unfold J;ring]
    exact O.inside
  let b := cutClock O.K-s
  let A := physicalSignedEvent F O.h O.S O.g O.g
  let x := fun z : DyadicWorld F =>
    physicalHalfRead F O.h (fun i => cutSign O.sg (z i).1) (cutClock O.K) false
  have bound := U J jl O.W O.ind O.noise O.h2 O.S O.ne O.band O.g O.cg O.gp O.sg O.K n (hi+b) inside
  have sub : A ∩ O.project ⁻¹' (reverseTests s hi J D f y n)ᶜ ⊆
      A ∩ (reverseTests (cutClock O.K) (hi+b) J D O.g x n)ᶜ := by
    intro z hz
    refine ⟨hz.1,fun h => hz.2 ?_⟩
    apply reverseTests_translate y x (O.project z) z s hi J D b n f O.g (O.read z) O.wall
    rw [show s+b = cutClock O.K by unfold b; ring]
    exact h
  have cost : (P : Measure Y).real (reverseTests s hi J D f y n)ᶜ ≤ C/D+L*δ := by
    rw [O.law _ me.compl]
    exact (div_le_div_of_nonneg_right (measureReal_mono sub) measureReal_nonneg).trans bound
  apply le_trans _ (cost.trans (show C/D+L*δ ≤ ε by linarith only [cd,ld]))
  apply measureReal_mono (compl_subset_compl.mpr ?_)
  intro z hz t ht
  exact hz.2.2 t ⟨by unfold J; linarith only [ht.1],by linarith only [ht.2,ju]⟩

#print axioms reverse_far_gap
end KiwiLean.R033
