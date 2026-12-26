import KiwiLean.R033.EscapeGradePrice
import KiwiLean.R033.EscapeAlgebraicWall
import KiwiLean.R033.ThreeEventRatio

/-! Conditional price of a single configuration on the true
three-stream sample, allowing different walls for the four tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem escapeWall_split (F : FBM (1/2)) (h : ℕ) (k : Fin 4 → ℝ → ℝ) :
    let A := observedPairEvent F h (fun i (z : DyadicWorld F) => (z i).1) (escapeWindow h)
    escapeWall F h k = threeConditions (A (k 0) (k 1)) (A (k 2) (k 3)) univ := by
  intro A
  ext z
  simp only [A,escapeWall,coupledFour,threeConditions,observedPairEvent,Set.mem_ofPred_eq,
    ←Fin.sum_univ_eq_sum_range,Set.mem_univ,and_true]
  constructor
  · intro H
    exact ⟨⟨H 0,H 1⟩,H 2,H 3⟩
  intro H i
  fin_cases i
  · exact H.1.1
  · exact H.1.2
  · exact H.2.1
  · exact H.2.2

theorem escape_grades_price (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {r : ℝ} (rp : 0 < r) (ru : r < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ terminalCut n →
      (∀ i, Measurable (escapeMark F n i) ∧ Integrable (fun z => escapeMark F n i z ^ 2) W) →
      ∀ k : Fin 4 → ℝ → ℝ, (∀ i, Continuous (k i)) → (∀ i, ∀ t ∈ escapeWindow (terminalCut n), 0 ≤ k i t) →
      ∀ (p : ℝ) (c : KacTag (terminalCut n) → Option ℕ),
      let V := Measure.pi fun _ : Fin 3 => W
      let A := escapeWall F (terminalCut n) k
      V.real (A ∩ {z | escapeGrades F n p z = c}) / V.real A ≤
        ∏ i, gradePrice C r (escapeLevel (terminalCut n) p i) (escapeMoment F W n i) (c i) := by
  obtain ⟨C,cp,price⟩ := escape_row_price F W ind noise rp ru
  refine ⟨C,cp,?_⟩
  intro n wh int k ck kp p c V A
  let h := terminalCut n
  let N := prefixCover h
  let l := fun i : Fin N => some (Sum.inl i : Fin N ⊕ Fin N)
  let u := fun i : Fin N => some (Sum.inr i : Fin N ⊕ Fin N)
  let t := fun i : Fin N => transferLevel p N i.val
  let E := fun g : Fin N → KacTag h =>
    {z | ∀ i, dyadBin (t i) (interiorMark F h i.val z) = c (g i)}
  let M := {z | dyadBin 1 (escapeMark F n none z) = c none}
  have eq : {z | escapeGrades F n p z = c} = threeConditions (E l) (E u) M := by
    ext z
    constructor
    · intro hz
      exact ⟨fun i => congrFun hz (l i),fun i => congrFun hz (u i),congrFun hz none⟩
    rintro ⟨left,right,mid⟩
    apply funext
    rintro (_|i)
    · exact mid
    cases i with
    | inl i => exact left i
    | inr i => exact right i
  have I (i : Fin N) : Integrable (fun z => interiorMark F h i.val z ^ 2) W := (int (l i)).2
  have row := price wh I (escapeWindow h) (escapeWindow_nonempty h) (escapeWindow_band h)
  have left := row (k 0) (k 1) (ck 0) (ck 1) (kp 0) (kp 1) t
    (fun i => transferLevel_pos ..) (c ∘ l)
  have right := row (k 2) (k 3) (ck 2) (ck 3) (kp 2) (kp 3) t
    (fun i => transferLevel_pos ..) (c ∘ u)
  have mid := gradePrice_ordinary W (int none).1 (int none).2 cp rp ru zero_lt_one (c none)
  unfold A V
  rw [eq,escapeWall_split,three_event_ratio,Fintype.prod_option,Fintype.prod_sum_type]
  rw [mul_comm _ (W.real M)]
  apply mul_le_mul mid _ (mul_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
    (div_nonneg measureReal_nonneg measureReal_nonneg))
    (gradePrice_nonneg (zero_le_one.trans cp) (escapeMoment_nonneg ..) ..)
  apply mul_le_mul left right (div_nonneg measureReal_nonneg measureReal_nonneg)
  exact Finset.prod_nonneg (fun _ _ => gradePrice_nonneg (zero_le_one.trans cp)
    (integral_nonneg (fun _ => sq_nonneg _)) ..)

#print axioms escape_grades_price
end KiwiLean.R033
