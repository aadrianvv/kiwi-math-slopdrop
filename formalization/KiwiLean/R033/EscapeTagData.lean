import KiwiLean.R033.PhysicalTagData
import KiwiLean.R033.InteriorMesh
import KiwiLean.R033.PhysicalTerminalTest
import KiwiLean.R033.PhysicalMiddleMean

/-! The two ends use the same summable mesh of thresholds, plus one
independent tag for the central word. All squared moments are taken
in the original, unconditioned sample. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def escapeLevel (h : ℕ) (p : ℝ) : KacTag h → ℝ
  | none => 1
  | some (.inl i) => transferLevel p (prefixCover h) i.val
  | some (.inr i) => transferLevel p (prefixCover h) i.val

theorem escapeLevel_pos (h : ℕ) (p : ℝ) (i : KacTag h) : 0 < escapeLevel h p i := by
  rcases i with _|i
  · exact zero_lt_one
  cases i <;> exact transferLevel_pos ..

def escapeMark (F : FBM (1/2)) (n : ℕ) : KacTag (terminalCut n) → DyadicWorld F → ℝ
  | none => fun z => middleMark n (terminalScale n) (ordinaryPhysicalStream F z)
  | some (.inl i) => interiorMark F (terminalCut n) i.val
  | some (.inr i) => interiorMark F (terminalCut n) i.val

def escapeMoment (F : FBM (1/2)) (W : Measure (DyadicWorld F)) (n : ℕ)
    (i : KacTag (terminalCut n)) : ℝ := ∫ z, escapeMark F n i z ^ 2 ∂W

theorem escapeMoment_nonneg (F : FBM (1/2)) (W : Measure (DyadicWorld F)) (n : ℕ)
    (i : KacTag (terminalCut n)) : 0 ≤ escapeMoment F W n i :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem escape_middle (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    {n : ℕ} (even : Even n) :
    Measurable (escapeMark F n none) ∧ Integrable (fun z => escapeMark F n none z ^ 2) W ∧
      escapeMoment F W n none ≤ 9 := by
  let X := fun (i : ℕ) (z : DyadicWorld F) => ordinaryPhysicalStream F z i
  have law (i) : MeasurePreserving (X i) W ν :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).comp raw
  have int (i) : Integrable (fun z => X i z ^ 2) W :=
    (law i).hasLaw.integrable_comp H.integrable_sq
  have mass (i) : (∫ z, X i z ^ 2 ∂W) ≤ 1 :=
    ((law i).hasLaw.integral_comp (f:=fun x : ℝ => x^2)
      (by fun_prop : Measurable (fun x : ℝ => x^2)).aestronglyMeasurable).trans_le m2.le
  have rp : 1 ≤ terminalScale n := by
    unfold terminalScale
    linarith only [Nat.cast_nonneg (α:=ℝ) (terminalCut n)]
  obtain ⟨mid,top⟩ := middle_squared_price W X (fun i => (law i).measurable) int mass even
    (zero_lt_one.trans_le rp)
  exact ⟨(physical_middle_mean W ν (ordinaryPhysicalStream F) raw H n (terminalScale n)).1,
    mid,top.trans (div_le_self (by norm_num) rp)⟩

theorem escape_moment_budget (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {γ B : ℝ} (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {p a r : ℝ} (pn : 0 ≤ p) (an : 0 ≤ a) (rp : 0 < r) (expo : 1 < r*(γ-2*p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, Even n →
      let v := escapeLevel (terminalCut n) p
      (∀ i, Measurable (escapeMark F n i) ∧ Integrable (fun z => escapeMark F n i z ^ 2) W) ∧
      (∑ i, (1+2*v i)^a * (escapeMoment F W n i / (v i)^2)^r) ≤ C := by
  obtain ⟨A,an',bound⟩ := interior_mark_budget F W noise bp I pn rp an expo
  refine ⟨(1+2*(1:ℝ))^a * (9/(1:ℝ)^2)^r + (A+A),by positivity,?_⟩
  intro n even v
  obtain ⟨mm,mid,top⟩ := escape_middle F ν H m2 W raw even
  obtain ⟨int,price⟩ := bound (terminalCut n)
  constructor
  · rintro (_|i)
    · exact ⟨mm,mid⟩
    cases i <;> exact ⟨interiorMark_meas ..,int _⟩
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (1+2*(1:ℝ))^a)
    exact rpow_le_rpow (div_nonneg (escapeMoment_nonneg ..) (sq_nonneg _))
      (div_le_div_of_nonneg_right top (sq_nonneg _)) rp.le
  let h := terminalCut n
  let t := transferLevel p (prefixCover h)
  let f := fun i => (1+2*t i)^a * ((∫ z, interiorMark F h i z ^ 2 ∂W)/(t i)^2)^r
  have endCost : (∑ i : Fin (prefixCover h), f i.val) ≤ A :=
    (Fin.sum_univ_eq_sum_range f _).trans_le price
  exact add_le_add endCost endCost

#print axioms escape_moment_budget
end KiwiLean.R033
