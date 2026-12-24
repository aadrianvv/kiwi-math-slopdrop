import KiwiLean.P4a.MolchanPrice
import KiwiLean.P4b.FBMProcess
import KiwiLean.P4b.GaussianGrid
import KiwiLean.P4b.LevelOne

/-! Continuum price for changing the level +1 to −1 from time one
onwards. The mesh contains its anchor at 1 on every refinement. -/
namespace KiwiLean.P4a.Molchan
open MeasureTheory ProbabilityTheory Real Filter Set
open KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped Topology
noncomputable section

variable {h T : ℝ} (F : FBM h)

def prob := levelOne (fun ω t ↦ F.B t ω) F.μ

def low (T : ℝ) : Set F.Ω := {ω | ∀ t ∈ Icc 1 T, F.B t ω ≤ -1}

private lemma b_cov {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cov[F.B s,F.B t;F.μ] = fractionalCov h s t := by
  simp only [covariance,F.centered,sub_zero]
  exact F.second _ _ hs ht

private lemma anchor (hh : 0 < h) {t : ℝ} (ht : 1 ≤ t) :
    (1:ℝ)/2 ≤ fractionalCov h t 1 := by
  have he := rpow_le_rpow (sub_nonneg.mpr ht) (show t - 1 ≤ t by linarith)
    (show 0 ≤ 2*h by positivity)
  rw [fractionalCov,one_rpow,abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith

private def sample (z : ℕ → Icc 1 T) (n : ℕ) : Option (Fin n) → ℝ
  | none => 1
  | some i => z i

private def checkAt (z : ℕ → Icc 1 T) (n : ℕ) : Set F.Ω :=
  {ω | ∀ i, F.B (sample z n i) ω ≤ -1}

private theorem check_price (hh : 0 < h) (hT : 1 ≤ T) (z : ℕ → Icc 1 T)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) (n : ℕ) :
    prob F T ^ (1+δ) ≤ exp (16/δ) * F.μ.real (checkAt F z n) := by
  have he (i) : sample z n i ∈ Icc 1 T := by
    cases i
    · exact ⟨le_rfl,hT⟩
    · exact (z _).property
  have hn (i) : 0 ≤ sample z n i := zero_le_one.trans (he i).1
  have hdg : fractionalCov h 1 1 = 1 := by
    rw [fractionalCov,sub_self,abs_zero,zero_rpow (by positivity),one_rpow]
    norm_num
  have hf := finite_price (gaussian_grid F.gaussian (sample z n))
    (fun _ ↦ F.centered _) (fun i j ↦ b_cov F (hn i) (hn j)) none hdg
    (fun i ↦ anchor hh (he i).1) hd hd'
  refine le_trans (rpow_le_rpow measureReal_nonneg (measureReal_mono ?_) (by positivity)) hf
  exact fun ω hw i ↦ hw _ ⟨hn i,(he i).2⟩

private lemma low_eq (z : ℕ → Icc 1 T) (hz : DenseRange z) (hT : 1 ≤ T) :
    low F T = ⋂ n, checkAt F z n := by
  ext ω
  rw [mem_iInter]
  constructor
  · intro h n i
    cases i
    · exact h 1 ⟨le_rfl,hT⟩
    · exact h _ (z _).property
  intro h t ht
  exact hz.induction_on (p := fun v ↦ F.B v ω ≤ -1) ⟨t,ht⟩
    (isClosed_le ((F.paths ω).comp continuous_subtype_val) continuous_const)
    (fun i ↦ h (i+1) (some ⟨i,Nat.lt_succ_self _⟩))

private lemma check_measurable (z : ℕ → Icc 1 T) (n : ℕ) :
    MeasurableSet (checkAt F z n) := by
  simp only [checkAt,ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (F.measurable _) measurable_const

theorem low_measurable (hT : 1 ≤ T) : MeasurableSet (low F T) := by
  let := (Set.nonempty_Icc.mpr hT).to_subtype
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (↥(Icc 1 T))
  rw [low_eq F z hz hT]
  exact MeasurableSet.iInter (check_measurable F z)

theorem low_price (hh : 0 < h) (hT : 1 ≤ T) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    prob F T ^ (1+δ) ≤ exp (16/δ) * F.μ.real (low F T) := by
  let := (Set.nonempty_Icc.mpr hT).to_subtype
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (↥(Icc 1 T))
  have ha : Antitone (checkAt F z) := by
    intro m n hmn ω hω i
    cases i with
    | none => exact hω none
    | some i => exact hω (some (Fin.castLE hmn i))
  have hl := tendsto_measure_iInter_atTop (μ := F.μ)
    (fun n ↦ (check_measurable F z n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [low_eq F z hz hT]
  exact ge_of_tendsto (((ENNReal.tendsto_toReal (measure_ne_top F.μ _)).comp hl).const_mul
    (exp (16/δ))) (Eventually.of_forall (check_price F hh hT z hd hd'))

#print axioms low_price
end
end KiwiLean.P4a.Molchan
