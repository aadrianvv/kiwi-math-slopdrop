import KiwiLean.R033.ZeroTerminalPrice

/-! The terminal decision on signed transforms is identical, sample by
sample, to the two zero barriers on the last fixed interval of the clock. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

def wallRead (F : FBM (1/2)) (h : ℕ) (sg : Bool) (z : DyadicWorld F) (t : ℝ) :=
  ∑ i ∈ Finset.range (prefixCover h), ordinaryRefPulse F i ((h:ℝ)+2) (cutSign sg (z i).1) t

theorem physicalSignedEvent_read (F : FBM (1/2)) (h : ℕ) (S : Set ℝ)
    (g : ℝ → ℝ) (z : DyadicWorld F) :
    z ∈ physicalSignedEvent F h S g g ↔ ∀ sg : Bool, ∀ t ∈ S, wallRead F h sg z t ≤ g t := by
  simp only [physicalSignedEvent,observedPairEvent,wallRead,←Fin.sum_univ_eq_sum_range,
    Set.mem_ofPred_eq]
  constructor
  · intro hz sg
    cases sg
    · exact hz.1
    exact hz.2
  exact fun hz => ⟨hz false,hz true⟩

theorem wallRead_terminal (F : FBM.{0} (1/2)) (h : ℕ) (sg : Bool) (z : DyadicWorld F)
    (u : ℝ) :
    wallRead F h sg z (u+log ((h:ℝ)+2)) ≤ 0 ↔
      signedTerminalPath F h sg z (exp (-u)) ≤ 0 := by
  have E := DFunLike.congr_fun (signedTerminal_rep F h sg z 0).2.1 u
  change sqrt 2 * exp (-u/2) * signedTerminalPath F h sg z (exp (-u)) =
    physicalTerminalPath F h 0 sg z u at E
  have read : wallRead F h sg z (u+log ((h:ℝ)+2)) =
      sqrt 2 * exp (-u/2) * signedTerminalPath F h sg z (exp (-u)) := by
    rw [E]
    simp only [wallRead,physicalTerminalPath,ContinuousMap.coe_mk,terminalShift,
      sub_zero,←Fin.sum_univ_eq_sum_range]
  rw [read]
  nth_rw 1 [← mul_zero (sqrt 2 * exp (-u/2))]
  exact mul_le_mul_iff_right₀ (by positivity)

theorem zeroTerminalPair_read (F : FBM.{0} (1/2)) (h : ℕ) (J : ℝ) (z : DyadicWorld F) :
    z ∈ zeroTerminalPair F h J ↔
      ∀ sg : Bool, ∀ t ∈ Icc (log ((h:ℝ)+2)-J) (log ((h:ℝ)+2)), wallRead F h sg z t ≤ 0 := by
  have E : z ∈ zeroTerminalPair F h J ↔
      ∀ sg : Bool, signedTerminalPath F h sg z ∈ zeroTerminalBand J := by
    constructor
    · intro hz sg
      cases sg
      · exact hz.1
      exact hz.2
    exact fun hz => ⟨hz false,hz true⟩
  let c := log ((h:ℝ)+2)
  rw [E]
  constructor
  · intro hz sg t ht
    have low : 1 ≤ exp (-(t-c)) := one_le_exp_iff.mpr (neg_nonneg.mpr (sub_nonpos.mpr ht.2))
    have high : exp (-(t-c)) ≤ exp J := exp_le_exp.mpr (by unfold c; linarith only [ht.1])
    have u := (wallRead_terminal F h sg z (t-c)).mpr (hz sg _ ⟨low,high⟩)
    rwa [sub_add_cancel] at u
  intro hz sg w hw
  have wp := zero_lt_one.trans_le hw.1
  have low : -log w + c ∈ Icc (c-J) c :=
    ⟨by linarith only [(log_le_iff_le_exp wp).mpr hw.2],by linarith only [log_nonneg hw.1]⟩
  have u := (wallRead_terminal F h sg z (-log w)).mp (hz sg _ low)
  rw [neg_neg,exp_log wp] at u
  exact u

#print axioms zeroTerminalPair_read
end KiwiLean.R033
