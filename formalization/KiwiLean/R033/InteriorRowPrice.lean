import KiwiLean.R033.InteriorRowMoment
import KiwiLean.R033.ObservedMultipleLevels
import KiwiLean.R033.PhysicalTerminalWindows

/-! Conditional large deviations on a single row retain any power
strictly below one of the ordinary probability. This is needed for
the logarithmic moment range just above three. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem interior_row_price (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {r : ℝ} (rp : 0 < r) (ru : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, 2 ≤ h → ∀ {L η : ℝ}, 0 ≤ L →
      ∀ i : Fin (prefixCover h), ∀ b : ℝ,
      (ProbabilityTheory.cond W (symmetricPhysicalEvent F h L η)).real
        {z | b ≤ interiorMark F h i.val z} ≤ C*(W.real {z | b ≤ interiorMark F h i.val z})^r := by
  have p : 1 < 1/r := (one_lt_div rp).mpr ru
  obtain ⟨C,cp,price⟩ := observed_multiple_levels F (Real.HolderConjugate.conjExponent p)
  refine ⟨C,cp,?_⟩
  intro h wh L η lp i b
  let T := Set.Icc (log 2) (log ((h:ℝ)+2))
  let k := fun t => L * exp (-η * min (t-log 2) (log ((h:ℝ)+2)-t))
  have ne : T.Nonempty := nonempty_Icc.mpr (log_le_log (by norm_num) (by simp))
  have band (x : ℝ) (hx : x ∈ T) : 2 ≤ exp x ∧ exp x ≤ (h:ℝ)+2 :=
    ⟨(log_le_iff_le_exp (by norm_num)).mp hx.1,(le_log_iff_exp_le (by positivity)).mp hx.2⟩
  have ck : Continuous k := by unfold k; fun_prop
  have pk (t : ℝ) (_ : t ∈ T) : 0 ≤ k t := mul_nonneg lp (exp_pos _).le
  let e := fun (j : ℕ) (z : DyadicWorld F) => (z j).1
  let f := interiorMark F h
  have both : iIndepFun (fun (j : ℕ) (z : DyadicWorld F) => (e j z,f j z)) W :=
    ind.comp (fun (j : ℕ) (w : SignBlock F (2^j)) =>
      (w.1,physicalErrorMark F (2^j) ((h:ℝ)+2) w))
      (fun _ => measurable_fst.prodMk (errorMark_meas ..))
  let d := fun j : Fin (prefixCover h) => j ≠ i
  let j : {l // ¬d l} := ⟨i,fun h => h rfl⟩
  have only (l : {l // ¬d l}) : l = j := Subtype.ext (not_ne_iff.mp l.property)
  let A := symmetricPhysicalEvent F h L η
  have ma : MeasurableSet A := physical_signed_meas F h T ne ck ck
  let B := {z | b ≤ f i.val z}
  have eq : {z | ∀ l : {l // ¬d l}, f l.val.val z ∈ Ici b} = B := by
    ext z
    constructor
    · exact fun hz => hz j
    intro hz l
    rw [only l]
    exact hz
  have top := price W e f noise (interiorMark_meas F h) both h wh d T ne band k k ck ck pk pk
    (fun _ => Ici b) (fun _ => measurableSet_Ici)
  dsimp only at top
  rw [eq,Finset.prod_eq_single j (fun l _ hl => (hl (only l)).elim)
    (fun hj => (hj (mem_univ _)).elim),one_div (1/r),one_div r,inv_inv] at top
  rw [measureReal_def,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm]
  simpa only [measureReal_def,div_eq_mul_inv] using! top

#print axioms interior_row_price
end KiwiLean.R033
