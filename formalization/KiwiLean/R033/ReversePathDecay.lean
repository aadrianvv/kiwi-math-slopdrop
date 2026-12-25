import KiwiLean.R033.ReversePathCluster

/-! The limiting low path retains the full exponential decay estimate
to the right of its cut. This controls the tails of the telescoping
reversed row expansion. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology

def reverseDecay (s D : ℝ) : Set C(ℝ,ℝ) :=
  {z | ∀ t, s ≤ t → |z t| ≤ D * exp (-(t-s)/2)}

theorem reverseDecay_closed (s D : ℝ) : IsClosed (reverseDecay s D) := by
  simp only [reverseDecay,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem reverse_decay_price (F : FBM.{0} (1/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : ProbabilityMeasure C(ℝ,ℝ)} {s w : ℝ} {f : ℝ → ℝ},
    ReverseObservation F P s f (fun y t => y t) w → ∀ {D : ℝ}, 0 < D →
      (P : Measure C(ℝ,ℝ)).real (reverseDecay s D)ᶜ ≤ C/D := by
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
  have incl : A ∩ O.project ⁻¹' (reverseDecay s D)ᶜ ⊆ A ∩ {z | D ≤ H z} := by
    intro z hz
    refine ⟨hz.1,?_⟩
    change D ≤ H z
    by_contra! h
    apply hz.2
    intro t ht
    have read := O.read z t
    change O.project z t = _ at read
    rw [read]
    have low := (physical_split_clock F O.h (e z) (cutClock O.K)).2.1
      (t+(cutClock O.K-s)) (by linarith only [ht])
    rw [show t+(cutClock O.K-s) - cutClock O.K = t-s by ring] at low
    exact low.trans (mul_le_mul_of_nonneg_right h.le (exp_pos _).le)
  rw [O.law _ (reverseDecay_closed s D).measurableSet.compl]
  refine (div_le_div_of_nonneg_right (measureReal_mono incl) measureReal_nonneg).trans ?_
  apply (le_div_iff₀ dp).mpr
  calc
    _ = D * O.W.real (A ∩ {z | D ≤ H z}) / O.W.real A := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right price measureReal_nonneg).trans B.2

theorem reverse_decay_limit (F : FBM.{0} (1/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : ℕ → ProbabilityMeasure C(ℝ,ℝ)}
    {μ : ProbabilityMeasure C(ℝ,ℝ)} {s : ℝ},
    Tendsto P atTop (𝓝 μ) → (∀ᶠ n in atTop, ∃ (f : ℝ → ℝ) (w : ℝ),
      Nonempty (ReverseObservation F (P n) s f (fun y t => y t) w)) →
    ∀ {D : ℝ}, 0 < D → (μ : Measure C(ℝ,ℝ)).real (reverseDecay s D)ᶜ ≤ C/D := by
  obtain ⟨C,cn,L⟩ := reverse_decay_price F
  refine ⟨C,cn,?_⟩
  intro P μ s weak obs D dp
  have closed := reverseDecay_closed s D
  have bound : ENNReal.ofReal (1-C/D) ≤ (μ : Measure C(ℝ,ℝ)) (reverseDecay s D) := by
    by_contra! h
    have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak closed
    obtain ⟨n,hn,_,_,⟨O⟩⟩ := ((eventually_lt_of_limsup_lt (hh.trans_lt h)).and obs).exists
    have p := L O dp
    rw [measureReal_compl closed.measurableSet,probReal_univ] at p
    exact hn.not_ge ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (sub_le_comm.mp p))
  rw [measureReal_compl closed.measurableSet,probReal_univ]
  exact sub_le_comm.mp ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp bound)

#print axioms reverse_decay_limit
end KiwiLean.R033
