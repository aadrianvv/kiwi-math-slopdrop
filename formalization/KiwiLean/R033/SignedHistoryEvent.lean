import KiwiLean.R033.SignedJointHistory
import KiwiLean.R033.ReverseSplitFactor

/-! At a dyadic upper endpoint the whole signed test is a pair of
tests on the zeroth cumulative paths. Each is exactly the prefix-suffix
decision at every depth. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

def historyTest (T : Set ℝ) (f : ℝ → ℝ) : Set ReverseHistory :=
  {z | ∀ t ∈ T, z 0 t ≤ f t}

theorem historyTest_meas (T : Set ℝ) (f : ℝ → ℝ) : MeasurableSet (historyTest T f) := by
  apply IsClosed.measurableSet
  simp only [historyTest,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem historyTest_split (m : ℕ) (T : Set ℝ) (f : ℝ → ℝ) :
    reverseSplit m ⁻¹' reverseAccept m T f = historyTest T f := by
  ext z
  have eq (t : ℝ) : (∑ i, (reverseSplit m z).1 i t) + (reverseSplit m z).2 0 t = z 0 t := by
    have e := congrArg (fun u : C(ℝ,ℝ) => u t) (reverse_rows_telescope 0 m z)
    simp only [suffixAt,Nat.zero_add,ContinuousMap.sum_apply,ContinuousMap.sub_apply] at e
    change (∑ i : Fin m, reverseRows z i.val t) + z (m+0) t = z 0 t
    rw [← Fin.sum_univ_eq_sum_range] at e
    rw [e,Nat.add_zero,sub_add_cancel]
  simp only [Set.mem_preimage,reverseAccept,historyTest,Set.mem_ofPred_eq,eq]

theorem full_reverse_read (F : FBM.{0} (1/2)) {h K : ℕ} (dy : (h:ℝ)+2 = actualStart K)
    (sg : Bool) (s : ℝ) (z : DyadicWorld F) (t : ℝ) :
    reversePhysicalHistory F h K sg s z 0 t =
      ∑ i : Fin (prefixCover h), ordinaryRefPulse F i.val ((h:ℝ)+2)
        (cutSign sg (z i.val).1) (t+(cutClock K-s)) := by
  simp only [reversePhysicalHistory,reversePhysicalPath,reverseClock,ContinuousMap.coe_mk,
    Nat.sub_zero,Nat.cast_zero,zero_mul,sub_zero,physicalHalfRead,splitRead]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  have lt : cutClock i < cutClock K :=
    log_lt_log (actualStart_pos _) ((actualStart_cover_lt i.isLt).trans_eq dy)
  simp [lt.not_ge]

theorem signed_history_event (F : FBM.{0} (1/2)) {h K : ℕ} (dy : (h:ℝ)+2 = actualStart K)
    (sg : Bool) (s l : ℝ) (f : ℝ → ℝ) :
    let b := cutClock K-s
    let T := historyTest (Icc l s) f
    physicalSignedEvent F h (Icc (l+b) (cutClock K)) (fun t => f (t-b)) (fun t => f (t-b)) =
      (fun z => (reversePhysicalHistory F h K sg s z,reversePhysicalHistory F h K (!sg) s z)) ⁻¹'
        (T ×ˢ T) := by
  intro b T
  ext z
  have eq (a : Bool) : reversePhysicalHistory F h K a s z ∈ T ↔
      ∀ t ∈ Icc (l+b) (cutClock K), (∑ i : Fin (prefixCover h), ordinaryRefPulse F i.val
        ((h:ℝ)+2) (cutSign a (z i.val).1) t) ≤ f (t-b) := by
    constructor
    · intro E t ht
      have u := E (t-b) ⟨by linarith only [ht.1],by unfold b; linarith only [ht.2]⟩
      rw [full_reverse_read F dy,← show b = cutClock K-s from rfl,sub_add_cancel] at u
      exact u
    · intro E t ht
      have u := E (t+b) ⟨by linarith only [ht.1],by unfold b; linarith only [ht.2]⟩
      rw [add_sub_cancel_right] at u
      rw [full_reverse_read F dy]
      exact u
  rw [Set.mem_preimage,Set.mem_prod,eq,eq]
  cases sg
  · exact Iff.rfl
  · exact and_comm

#print axioms signed_history_event
end KiwiLean.R033
