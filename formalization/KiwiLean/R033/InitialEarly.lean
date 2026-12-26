import KiwiLean.R033.InitialLate

/-! A fixed finite prefix test with a stricter wall on the initial time interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def initialTest (F : FBM (1/2)) (K : ℕ) (s L η r : ℝ) :=
  let f := fun t => L * exp (-η * (t-log 2)) - r
  physicalSignedEvent F (firstDyadSite K) (Icc (log 2) s) f f

theorem initialTest_mark (F : FBM.{0} (1/2)) (K : ℕ) {s : ℝ} (sp : log 2 ≤ s)
    (L η r : ℝ) : InitialMark F K (initialTest F K s L η r) := by
  refine ⟨physical_signed_meas F _ _ (nonempty_Icc.mpr sp) (by fun_prop) (by fun_prop),?_⟩
  intro x y he
  have read (sg : Bool) (t : ℝ) :
      wallRead F (firstDyadSite K) sg x t = wallRead F (firstDyadSite K) sg y t := by
    rw [wallRead,wallRead,reverse_cover (actualStart_eq K).symm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i (Finset.mem_range.mp hi)]
  simp only [initialTest,physicalSignedEvent_read,read]

theorem initialEarly_bound (F : FBM (1/2)) {h k K : ℕ} (size : firstDyadSite K ≤ h)
    (kk : k ≤ K) {D s r : ℝ} (dp : 0 < D) (loc : s ≤ cutClock K)
    (gap : D * exp (-2*(cutClock K-s)) ≤ r)
    {sg : Bool} {z : DyadicWorld F} (small : initialHeight F h K sg z ≤ D)
    (x : DyadicWorld F) {t : ℝ} (ht : t ≤ s) :
    |wallRead F h sg (initialReplace k z x) t -
      wallRead F (firstDyadSite K) sg (initialReplace k z x) t| ≤ r := by
  have e : log 2 + (s-log 2) = s := by ring
  have err := zeroInitial_error F size (δ:=r) (J:=s-log 2) dp (by rw [e]; exact loc)
    (by rw [e]; exact gap) small (t:=t) (by rwa [e])
  have le := firstDyad_strict.monotone kk
  rw [initialReplace_difference F (le.trans size),initialReplace_difference F le]
  convert err using 2
  ring

theorem initialSmallMargin {k : ℕ} {s δ t : ℝ} (dp : 0 < δ)
    (ks : cutClock k ≤ s) (ht : t ∈ Icc (log 2) s) :
    2 * (δ * exp (-(1/4:ℝ)*(s-log 2)) / 2) ≤ δ * exp (-(1/4)*|t-cutClock k|) := by
  have low : log 2 ≤ cutClock k := by
    rw [cutClock_embedding]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two))
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ dp.le
  apply exp_le_exp.mpr
  have h : |t-cutClock k| ≤ s-log 2 := abs_le.mpr
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  linarith

#print axioms initialEarly_bound
end KiwiLean.R033
