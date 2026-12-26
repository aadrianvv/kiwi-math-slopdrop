import KiwiLean.R033.PhysicalReverseTest
import KiwiLean.R033.PhysicalCutPosterior
import KiwiLean.R033.SignedRadialPrice

/-! A uniform good-suffix bound for either actual sign under joint
conditioning. The two costs come from the cut-height moment and the
small tightening. Neither depends on the window, cut or test depth. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem signed_reverse_tests_after (F : FBM.{0} (1/2)) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ {D δ : ℝ}, 0 < D → 0 < δ → δ ≤ 1 →
    ∃ J₀ : ℝ, 0 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W],
    iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W →
    (∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ)) →
    ∀ {h : ℕ}, 2 ≤ h → ∀ S : Set ℝ, S.Nonempty →
    (∀ t ∈ S, 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2) →
    ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ S, 0 ≤ f t) →
    ∀ (sg : Bool) (K n : ℕ) (hi : ℝ), Icc (cutClock K-J-n) (cutClock K) ⊆ S →
    let A := physicalSignedEvent F h S f f
    let y := fun z : DyadicWorld F =>
      physicalHalfRead F h (fun i => cutSign sg (z i).1) (cutClock K) false
    W.real (A ∩ (reverseTests (cutClock K) hi J D f y n)ᶜ) / W.real A ≤ C/D+L*δ := by
  obtain ⟨C,cp,posterior⟩ := physical_cut_posterior F
  obtain ⟨L,lp,price⟩ := signed_radial_price
  refine ⟨C,L,cp,lp,?_⟩
  intro D δ dp pos d
  obtain ⟨j,jp,base⟩ := reverse_shave_width dp.le pos
  refine ⟨j,jp,?_⟩
  intro J hj
  have margin : (D+1)*exp (-(1/4:ℝ)*J) ≤ δ := by
    refine le_trans (b := (D+1)*exp (-(1/4:ℝ)*j)) ?_ base
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have jp := jp.trans hj
  intro W _ ind noise h h2 S ne band f cf fp sg K n hi inside
  let g := radialShave (cutClock K) (1/4) δ f
  have cg : Continuous g := radialShave_cont _ _ _ cf
  have sub : physicalSignedEvent F h S g g ⊆ physicalSignedEvent F h S f f := by
    have le (t) : g t ≤ f t := sub_le_self _ (mul_nonneg pos.le (exp_pos _).le)
    intro z hz
    exact ⟨fun t ht => (hz.1 t ht).trans (le t),fun t ht => (hz.2 t ht).trans (le t)⟩
  have P := price F W ind noise h2 S ne band f cf fp (cutClock K) δ ⟨pos.le,d⟩
  have M := posterior W ind noise h h2 S ne band f f cf cf fp fp sg K
  refine physical_reverse_test F h W (fun z i => cutSign sg (z i).1)
    (physical_signed_meas F h S ne cf cf) (physical_signed_meas F h S ne cg cg)
    sub (mul_nonneg lp pos.le) P dp jp n margin f M.1 M.2 ?_
  intro z hz t ht
  cases sg with
  | false => exact hz.1 t (inside ht)
  | true => exact hz.2 t (inside ht)

theorem signed_reverse_tests (F : FBM.{0} (1/2)) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ {D δ : ℝ}, 0 < D → 0 < δ → δ ≤ 1 →
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W],
    iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W →
    (∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ)) →
    ∀ {h : ℕ}, 2 ≤ h → ∀ S : Set ℝ, S.Nonempty →
    (∀ t ∈ S, 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2) →
    ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ S, 0 ≤ f t) →
    ∀ (sg : Bool) (K n : ℕ) (hi : ℝ), Icc (cutClock K-J-n) (cutClock K) ⊆ S →
    let A := physicalSignedEvent F h S f f
    let y := fun z : DyadicWorld F =>
      physicalHalfRead F h (fun i => cutSign sg (z i).1) (cutClock K) false
    W.real (A ∩ (reverseTests (cutClock K) hi J D f y n)ᶜ) / W.real A ≤ C/D+L*δ := by
  obtain ⟨C,L,cp,lp,price⟩ := signed_reverse_tests_after F
  refine ⟨C,L,cp,lp,?_⟩
  intro D δ dp pos d
  obtain ⟨J,jp,H⟩ := price dp pos d
  exact ⟨J,jp,H J le_rfl⟩

#print axioms signed_reverse_tests
end KiwiLean.R033
