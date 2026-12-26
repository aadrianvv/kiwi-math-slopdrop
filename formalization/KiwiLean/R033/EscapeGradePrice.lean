import KiwiLean.R033.DyadicLevels
import KiwiLean.R033.EscapeTagData
import KiwiLean.R033.PhysicalSlotWeight
import KiwiLean.R033.ObservedMultipleLevels

/-! A selected dyadic mark costs a Hölder power of its usual Markov
bound, even on the actual coupled Gaussian survival event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def gradePrice (C r v M : ℝ) : Option ℕ → ℝ
  | none => 1
  | some k => C * (M / ((2:ℝ)^k * v)^2)^r

theorem gradePrice_nonneg {C M : ℝ} (cn : 0 ≤ C) (mn : 0 ≤ M) (r v : ℝ)
    (c : Option ℕ) : 0 ≤ gradePrice C r v M c := by
  cases c <;> unfold gradePrice <;> positivity

theorem gradePrice_markov {Y : Type} [MeasurableSpace Y] (W : Measure Y) [IsProbabilityMeasure W]
    {f : Y → ℝ} (mf : Measurable f) (I : Integrable (fun z => f z ^ 2) W)
    {C r v : ℝ} (cp : 0 ≤ C) (rp : 0 < r) (vp : 0 < v) (c : Option ℕ) (g : c ≠ none) :
    C * (W.real {z | dyadBin v (f z) = c})^r ≤ gradePrice C r v (∫ z, f z ^ 2 ∂W) c := by
  rcases c with _|k
  · contradiction
  apply mul_le_mul_of_nonneg_left _ cp
  apply rpow_le_rpow measureReal_nonneg _ rp.le
  exact level_square_markov W f I (dyadBin_measurable_level vp mf _)
    (by positivity) (fun _ hz => ((dyadBin_eq_some vp k).mp hz).1)

theorem gradePrice_ordinary {Y : Type} [MeasurableSpace Y]
    (W : Measure Y) [IsProbabilityMeasure W]
    {f : Y → ℝ} (mf : Measurable f) (I : Integrable (fun z => f z ^ 2) W)
    {C r v : ℝ} (cp : 1 ≤ C) (rp : 0 < r) (ru : r < 1) (vp : 0 < v) (c : Option ℕ) :
    W.real {z | dyadBin v (f z) = c} ≤ gradePrice C r v (∫ z, f z ^ 2 ∂W) c := by
  by_cases g : c = none
  · rw [g,gradePrice]
    exact measureReal_le_one
  have E := gradePrice_markov W mf I (zero_le_one.trans cp) rp vp c g
  exact (Real.self_le_rpow_of_le_one measureReal_nonneg measureReal_le_one ru.le).trans
    ((le_mul_of_one_le_left (Real.rpow_nonneg measureReal_nonneg _) cp).trans E)

theorem escape_row_price (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {r : ℝ} (rp : 0 < r) (ru : r < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {h : ℕ}, 2 ≤ h →
      (∀ i : Fin (prefixCover h), Integrable (fun z => interiorMark F h i.val z ^ 2) W) →
      ∀ S : Set ℝ, S.Nonempty → (∀ t ∈ S, 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2) →
      ∀ k l : ℝ → ℝ, Continuous k → Continuous l → (∀ t ∈ S, 0 ≤ k t) → (∀ t ∈ S, 0 ≤ l t) →
      ∀ (v : Fin (prefixCover h) → ℝ), (∀ i, 0 < v i) → ∀ c : Fin (prefixCover h) → Option ℕ,
      let A := observedPairEvent F h (fun i (z : DyadicWorld F) => (z i).1) S k l
      W.real (A ∩ {z | ∀ i, dyadBin (v i) (interiorMark F h i.val z) = c i}) / W.real A ≤
        ∏ i, gradePrice C r (v i) (∫ z, interiorMark F h i.val z ^ 2 ∂W) (c i) := by
  have p : 1 < 1/r := (one_lt_div rp).mpr ru
  obtain ⟨B,bp,price⟩ := observed_multiple_levels F (Real.HolderConjugate.conjExponent p)
  let C := max B 1
  have cp : 1 ≤ C := le_max_right ..
  refine ⟨C,cp,?_⟩
  intro h wh int S ne band k l ck cl kp lp v vp c A
  let d := fun i => c i = none
  let e := fun (i : ℕ) (z : DyadicWorld F) => (z i).1
  let f := interiorMark F h
  have both : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => (e i z,f i z)) W :=
    ind.comp (fun (i : ℕ) (w : SignBlock F (2^i)) =>
      (w.1,physicalErrorMark F (2^i) ((h:ℝ)+2) w))
      (fun _ => measurable_fst.prodMk (errorMark_meas ..))
  let T := fun i : {j // ¬d j} => {x | dyadBin (v i.val) x = c i.val}
  have top := price W e f noise (interiorMark_meas F h) both h wh d S ne band k l ck cl kp lp
    T (fun i => dyadBin_measurable_level (vp i.val) measurable_id _)
  dsimp only at top
  rw [one_div (1/r),one_div r,inv_inv] at top
  let G := fun i : Fin (prefixCover h) =>
    gradePrice C r (v i) (∫ z, interiorMark F h i.val z ^ 2 ∂W) (c i)
  have erase : (∏ i : {j // ¬d j}, G i.val) = ∏ i, G i := by
    rw [product_erased_none c G]
    apply Finset.prod_congr rfl
    intro i _
    split
    · rename_i eq
      rw [show G i = 1 by unfold G; rw [eq,gradePrice]]
    · rfl
  change _ ≤ ∏ i, G i
  rw [←erase]
  refine le_trans ?_ (top.trans ?_)
  · apply div_le_div_of_nonneg_right _ measureReal_nonneg
    exact measureReal_mono (fun z hz => ⟨hz.1,fun i => hz.2 i.val⟩)
  apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg bp.le (rpow_nonneg measureReal_nonneg _))
  intro i _
  exact (mul_le_mul_of_nonneg_right (show B ≤ C from le_max_left ..)
    (rpow_nonneg measureReal_nonneg _)).trans (gradePrice_markov W (interiorMark_meas ..)
      (int i.val) (zero_le_one.trans cp) rp (vp i.val) (c i.val) i.property)

#print axioms escape_row_price
end KiwiLean.R033
