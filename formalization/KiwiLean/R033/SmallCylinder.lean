import KiwiLean.R033.FourAnnulusDecision

/-! A fixed open prefix test, with a separate strict condition
on the constant coefficient. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

def smallCylinder (m : ℕ) (J : Set ℝ) : Set (Fin (m+1) → ℝ) :=
  {v | v 0 < 0 ∧ ∀ x ∈ J, finiteKac (m+1) v x < 0}

theorem smallCylinder_open (m : ℕ) {J : Set ℝ} (jc : IsCompact J) :
    IsOpen (smallCylinder m J) := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp jc
  have P : Continuous (fun z : (Fin (m+1) → ℝ) × J => finiteKac (m+1) z.1 z.2) := by
    unfold finiteKac
    fun_prop
  have U := isClosedMap_fst_of_compactSpace _ (isClosed_le (f:=fun _ => (0:ℝ)) continuous_const P)
  have eq : smallCylinder m J = {v : Fin (m+1) → ℝ | v 0 < 0} ∩
      (Prod.fst '' {z : (Fin (m+1) → ℝ) × J | 0 ≤ finiteKac (m+1) z.1 z.2})ᶜ := by
    ext z
    simp [smallCylinder]
  rw [eq]
  exact (isOpen_lt (continuous_apply _) continuous_const).inter U.isOpen_compl

theorem cylinder_read {F : FBM (1/2)} {n m : ℕ} (h : m+1 ≤ terminalCut n)
    (J : Set ℝ) (rev : Bool) (z : Fin 3 → DyadicWorld F) :
    let u := orderedDegree F n rev z
    let X := seqPrefix (m+1) ∘ ordinaryPhysicalStream F
    X (orderedReplica F rev z) ∈ smallCylinder m J ↔
      u 0 < 0 ∧ u ∈ smallNegative (m+1) J := by
  intro u X
  have eq : seqPrefix (m+1) u = X (orderedReplica F rev z) :=
    orderedDegree_prefix z h rev
  rw [←eq]
  have e (x) : finiteKac (m+1) (seqPrefix (m+1) u) x = (kac (m+1) u).eval x :=
    finite_kac_at_prefix u _ x
  simp only [smallCylinder,mem_ofPred_eq,e,smallNegative]
  rfl

#print axioms cylinder_read
end KiwiLean.R033
