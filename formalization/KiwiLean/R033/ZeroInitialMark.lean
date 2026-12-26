import KiwiLean.R033.ZeroTerminalRead
import KiwiLean.R033.ReversePhysicalRows

/-! Initial reference tests can be replaced by fixed finite-row events.
The omitted noisy suffix is controlled by one height at the cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def zeroInitial (F : FBM (1/2)) (k : ℕ) (J δ : ℝ) :=
  physicalSignedEvent F (firstDyadSite k) (Set.Icc (log 2) (log 2+J)) (fun _ => δ) (fun _ => δ)

theorem zeroInitial_mark (F : FBM.{0} (1/2)) (k : ℕ) {J : ℝ} (jp : 0 ≤ J) (δ : ℝ) :
    InitialMark F k (zeroInitial F k J δ) := by
  refine ⟨physical_signed_meas F _ _ (Set.nonempty_Icc.mpr (le_add_of_nonneg_right jp))
    continuous_const continuous_const,?_⟩
  intro x y he
  have read (sg : Bool) (t : ℝ) :
      wallRead F (firstDyadSite k) sg x t = wallRead F (firstDyadSite k) sg y t := by
    rw [wallRead,wallRead,reverse_cover (actualStart_eq k).symm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i (Finset.mem_range.mp hi)]
  simp only [zeroInitial,physicalSignedEvent_read,read]

def initialHeight (F : FBM (1/2)) (h k : ℕ) (sg : Bool) (z : DyadicWorld F) :=
  physicalCutHeight F h (fun i => cutSign sg (z i).1) (cutClock k)

theorem zeroInitial_low (F : FBM (1/2)) {h k : ℕ} (size : firstDyadSite k ≤ h)
    (sg : Bool) (z : DyadicWorld F) (t : ℝ) :
    wallRead F (firstDyadSite k) sg z t =
      physicalHalfRead F h (fun i => cutSign sg (z i).1) (cutClock k) false t := by
  have cap : actualStart k ≤ (h:ℝ)+2 := by
    rw [actualStart_eq]
    exact add_le_add_left (by exact_mod_cast size) 2
  have kn : k ≤ prefixCover h :=
    firstDyad_strict.le_iff_le.mp (size.trans (prefixCover_large h))
  rw [wallRead,reverse_low_sum F kn,reverse_cover (actualStart_eq k).symm]
  apply Finset.sum_congr rfl
  intro i hi
  have endp : actualStart i + 2*((2^i : ℕ):ℝ) = actualStart (i+1) := by
    simp only [actualStart,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    ring
  have next : actualStart (i+1) ≤ actualStart k :=
    actualStart_strictMono.monotone (Finset.mem_range.mp hi)
  rw [ordinaryRefPulse,ordinaryRefPulse,endp,←actualStart_eq,min_eq_right next,
    min_eq_right (next.trans cap)]

theorem zeroInitial_error (F : FBM (1/2)) {h k : ℕ} (size : firstDyadSite k ≤ h)
    {D J δ : ℝ} (dp : 0 < D) (loc : log 2+J ≤ cutClock k)
    (gap : D * exp (-2*(cutClock k-(log 2+J))) ≤ δ)
    {sg : Bool} {z : DyadicWorld F} (small : initialHeight F h k sg z ≤ D)
    {t : ℝ} (ht : t ≤ log 2+J) :
    |wallRead F h sg z t - wallRead F (firstDyadSite k) sg z t| ≤ δ := by
  let e := fun i => cutSign sg (z i).1
  obtain ⟨eq,_,high⟩ := physical_split_clock F h e (cutClock k)
  rw [zeroInitial_low F size,wallRead,←eq,add_sub_cancel_left]
  refine (high t (ht.trans loc)).trans ((mul_le_mul small (exp_le_exp.mpr ?_)
    (exp_pos _).le dp.le).trans gap)
  linarith only [ht]

#print axioms zeroInitial_mark
#print axioms zeroInitial_error
end KiwiLean.R033
