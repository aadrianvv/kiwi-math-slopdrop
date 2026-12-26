import KiwiLean.R033.SecondPhysicalEvent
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

theorem second_row_price (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {r : ℝ} (rp : 0 < r) (ru : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, 2 ≤ h → ∀ {L η : ℝ}, 0 ≤ L →
      ∀ i : Fin (prefixCover h), ∀ b : ℝ,
      (ProbabilityTheory.cond W (secondPhysicalEvent F h L η)).real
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
  let A := secondPhysicalEvent F h L η
  have ma : MeasurableSet A := secondPhysicalEvent_meas F h L η
  let B := {z | b ≤ f i.val z}
  have eq : {z | ∀ l : {l // ¬d l}, f l.val.val z ∈ Ici b} = B := by
    ext z
    constructor
    · exact fun hz => hz j
    intro hz l
    rw [only l]
    exact hz
  have cost : 0 ≤ C*(W.real B)^r := mul_nonneg cp.le (Real.rpow_nonneg measureReal_nonneg _)
  let a := fun n : ℕ => physicalSignedEvent F h T (fun _ => n) k
  have m : Monotone a := by
    intro n m nm z hz
    exact ⟨fun x hx => (hz.1 x hx).trans (by change (n:ℝ) ≤ m; exact_mod_cast nm),hz.2⟩
  have mp : A = ⋃ n : ℕ, a n := physical_second_union F h _ isCompact_Icc _
  have top (n : ℕ) : W.real (a n ∩ B) / W.real (a n) ≤ C*(W.real B)^r := by
    have H := price W e f noise (interiorMark_meas F h) both h wh d T ne band (fun _ => n) k
      continuous_const ck (fun _ _ => Nat.cast_nonneg n) pk (fun _ => Ici b)
      (fun _ => measurableSet_Ici)
    dsimp only at H
    rw [eq,Finset.prod_eq_single j (fun l _ hl => (hl (only l)).elim)
      (fun hj => (hj (mem_univ _)).elim),one_div (1/r),one_div r,inv_inv] at H
    exact H
  have high : W.real (A ∩ B) / W.real A ≤ C*(W.real B)^r := by
    by_cases zero : W.real A = 0
    · simpa only [zero,div_zero] using cost
    have num : Tendsto (fun n => W.real (a n ∩ B)) atTop (𝓝 (W.real (A ∩ B))) := by
      rw [mp,Set.iUnion_inter]
      exact (ENNReal.tendsto_toReal (measure_ne_top W _)).comp (tendsto_measure_iUnion_atTop
        (μ:=W) (show Monotone (fun n => a n ∩ B) from
          fun _ _ h => inter_subset_inter (m h) (Subset.refl _)))
    have den : Tendsto (fun n => W.real (a n)) atTop (𝓝 (W.real A)) := by
      rw [mp]
      exact (ENNReal.tendsto_toReal (measure_ne_top W _)).comp (tendsto_measure_iUnion_atTop m)
    exact le_of_tendsto (num.div den zero) (Eventually.of_forall top)
  rw [measureReal_def,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm]
  simpa only [measureReal_def,div_eq_mul_inv] using! high

#print axioms second_row_price
end KiwiLean.R033
