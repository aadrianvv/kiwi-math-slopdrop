import KiwiLean.R033.SignedTerminalRead
import KiwiLean.R033.SignedTerminalWall
import KiwiLean.R033.PhysicalBudgetPath

/-! The strict finite-polynomial test on the compact right interval,
and a pathwise comparison retaining both signs and both orientations. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def terminalCut (n : ℕ) := 2*(n/4)

def terminalScale (n : ℕ) : ℝ := (terminalCut n : ℝ) + 2

def terminalRatio (n : ℕ) : ℝ := ((n:ℝ)+4)/terminalScale n

def compactKacValue (n : ℕ) (v : ℕ → ℝ) (rev sg : Bool) (w : ℝ) : ℝ :=
  (kac (n+1) (if rev then fun i => v (n-i) else v)).eval
    ((if sg then -1 else 1) * exp (-(w / terminalScale n)))

def compactKacRight (n : ℕ) (K : ℝ) : Set (ℕ → ℝ) :=
  {v | ∀ rev sg : Bool, ∀ w ∈ Icc 0 K, compactKacValue n v rev sg w < 0}

theorem compactKacRight_open (n : ℕ) (K : ℝ) : IsOpen (compactKacRight n K) := by
  simp only [compactKacRight,ofPred_forall]
  apply isOpen_iInter_of_finite
  intro rev
  apply isOpen_iInter_of_finite
  intro sg
  have H : Continuous (fun p : (ℕ → ℝ) × ℝ => compactKacValue n p.1 rev sg p.2) := by
    cases rev <;> simp only [compactKacValue,kac_eval,Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
  let G := fun v : ℕ → ℝ => (⟨compactKacValue n v rev sg,H.comp (continuous_const.prodMk
    continuous_id)⟩ : C(ℝ,ℝ))
  have C : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G H
  have T := (compactSignedStrict_open K 0).preimage C
  simpa only [Set.preimage_ofPred_eq,ContinuousMap.zero_apply,G,ContinuousMap.coe_mk,
    ofPred_forall,preimage_iInter] using T

def physicalTerminalWord (F : FBM (1/2)) (n : ℕ) (z : Fin 3 → DyadicWorld F) : ℕ → ℝ :=
  threePiece n (terminalCut n) (ordinaryPhysicalStream F (z 0)) (ordinaryPhysicalStream F (z 1))
    (ordinaryPhysicalStream F (z 2))

def physicalTerminalTest (F : FBM (1/2)) (n : ℕ) (K : ℝ) :=
  physicalTerminalWord F n ⁻¹' compactKacRight n K

theorem physicalTerminalTest_meas (F : FBM (1/2)) (raw : Measurable (ordinaryPhysicalStream F))
    (n : ℕ) (K : ℝ) : MeasurableSet (physicalTerminalTest F n K) := by
  apply (compactKacRight_open n K).measurableSet.preimage
  apply Measurable.of_eval
  intro i
  simp only [physicalTerminalWord,threePiece]
  split_ifs <;> exact (measurable_pi_apply _).comp (raw.comp (measurable_pi_apply _))

theorem terminal_cut_bound (F : FBM.{0} (1/2)) (n : ℕ) (z : Fin 3 → DyadicWorld F)
    {K b : ℝ} (bound : ∀ w : ℝ, 0 ≤ w → w ≤ K → ∀ rev sg : Bool,
      |wholeRightTarget F n z rev sg w| ≤ wholeRightError F n K z) (small : wholeRightError F n K z < b) :
    let y := signedTerminalFour F (terminalCut n) z
    (y ∈ compactTerminalTest K (terminalRatio n) (-b) → z ∈ physicalTerminalTest F n K) ∧
    (z ∈ physicalTerminalTest F n K → y ∈ compactTerminalTest K (terminalRatio n) b) := by
  intro y
  let c := fun w => exp (-(w / terminalScale n)*2) / sqrt (terminalScale n)
  have cp (w) : 0 < c w := by unfold c terminalScale; positivity
  let v := physicalTerminalWord F n z
  have eq (rev sg : Bool) (w : ℝ) : wholeRightTarget F n z rev sg w =
      c w * compactKacValue n v rev sg w - terminalJoined (terminalRatio n) rev sg y w := by
    unfold wholeRightTarget
    dsimp only
    rw [sub_div,terminalJoined_read]
    exact congrArg (· - terminalJoined (terminalRatio n) rev sg y w)
      (div_mul_eq_mul_div _ _ _).symm
  constructor
  · intro hy rev sg w hw
    have d := (abs_lt.mp ((bound w hw.1 hw.2 rev sg).trans_lt small)).2
    rw [eq] at d
    have low : terminalJoined (terminalRatio n) rev sg y w ≤ -b := hy rev sg w hw
    change compactKacValue n v rev sg w < 0
    exact neg_of_mul_neg_right (by linarith only [d,low] :
      c w * compactKacValue n v rev sg w < 0) (cp w).le
  intro hz rev sg w hw
  have d := (abs_lt.mp ((bound w hw.1 hw.2 rev sg).trans_lt small)).1
  rw [eq] at d
  have neg := mul_neg_of_pos_of_neg (cp w) (show compactKacValue n v rev sg w < 0 from hz rev sg w hw)
  change terminalJoined (terminalRatio n) rev sg y w ≤ b
  linarith only [d,neg]

#print axioms terminal_cut_bound
end KiwiLean.R033
