import KiwiLean.R398.StopTerminal

/-!
# Finite histories on the independent site space

Each level is a finite partition by history. A block integral is the
unnormalized integral on one cell, so no regular conditional probability
is needed. Arbitrarily many inactive cells can pad shorter paths. The
flow identity is proved for every test function of a state.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory
open scoped Real Topology
noncomputable section

structure Block where
  start : State
  cell : Set Config
  next : Config → State

def Block.Active (B : Block) : Prop := ∃ ω ∈ B.cell, B.next ω ≠ B.start

def Block.mass (B : Block) := (siteLaw critical).real B.cell

theorem Block.mass_nonneg (B : Block) : 0 ≤ B.mass := measureReal_nonneg

def Block.delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Block) (g : State → E) : E :=
  ∫ ω in B.cell, g (B.next ω) - g B.start ∂siteLaw critical

theorem Block.delta_inactive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Block} (me : MeasurableSet B.cell) (h : ¬B.Active) (g : State → E) : B.delta g = 0 := by
  have eq : EqOn (fun ω => g (B.next ω) - g B.start) (fun _ => 0) B.cell := by
    intro ω mem
    change g (B.next ω) - g B.start = 0
    rw [show B.next ω = B.start from by_contra fun ne => h ⟨ω,mem,ne⟩,sub_self]
  rw [delta,setIntegral_congr_fun me eq,integral_zero]

structure Trace (U : Set Site) where
  height : ℕ
  width : ℕ
  label : ℕ → Config → Fin width
  state : ℕ → Fin width → State
  locality : ∀ j (ω ν : Config), (∀ x ∈ U, ω x = ν x) → label j ω = label j ν
  starts : ∀ ω, state 0 (label 0 ω) = initial

namespace Trace

variable {U : Set Site} (T : Trace U)

abbrev Index := Fin T.height × Fin T.width

def atTime (j : ℕ) (ω : Config) := T.state j (T.label j ω)

def terminal := T.atTime T.height

def block (i : T.Index) : Block where
  start := T.state i.1 i.2
  cell := {ω | T.label i.1 ω = i.2}
  next := T.atTime (i.1.val + 1)

theorem atTime_local (j : ℕ) : Local U (T.atTime j) := by
  intro ω ν he
  rw [atTime,atTime,T.locality _ _ _ he]

theorem terminal_local : Local U T.terminal := T.atTime_local _

theorem cell_measurable (fin : U.Finite) (i : T.Index) :
    MeasurableSet (T.block i).cell :=
  measurableSet_eq_fun (finite_local_measurable fin (T.locality _)) measurable_const

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem integrable (fin : U.Finite) (g : State → E) (j : ℕ) :
    Integrable (fun ω => g (T.atTime j ω)) (siteLaw critical) := by
  have m : Measurable (fun ω => g (T.atTime j ω)) :=
    finite_local_measurable fin fun ω ν he => congrArg g (T.atTime_local j ω ν he)
  obtain ⟨C,b⟩ := (finite_range (fun i => ‖g (T.state j i)‖)).bddAbove
  exact Integrable.mono' (integrable_const C) m.aestronglyMeasurable
    (Eventually.of_forall fun ω => b ⟨T.label j ω,rfl⟩)

omit [CompleteSpace E] in
theorem step (fin : U.Finite) (g : State → E) (j : Fin T.height) :
    (∑ i : Fin T.width, (T.block (j,i)).delta g) =
      (∫ ω, g (T.atTime (j.val+1) ω) ∂siteLaw critical) -
      (∫ ω, g (T.atTime j ω) ∂siteLaw critical) := by
  let f (i : Fin T.width) := (T.block (j,i)).cell.indicator
    (fun ω => g (T.atTime (j.val+1) ω) - g (T.state j i))
  have ok (i : Fin T.width) : Integrable (f i) (siteLaw critical) :=
    ((T.integrable fin g _).sub (integrable_const _)).indicator (T.cell_measurable fin _)
  have eq (i : Fin T.width) : (T.block (j,i)).delta g = ∫ ω, f i ω ∂siteLaw critical :=
    (integral_indicator (T.cell_measurable fin (j,i))).symm
  have single (ω : Config) : ∑ i, f i ω = g (T.atTime (j.val+1) ω) - g (T.atTime j ω) := by
    rw [Finset.sum_eq_single (T.label j ω)]
    · exact indicator_of_mem (by rfl : ω ∈ (T.block (j,T.label j ω)).cell) _
    · intro i _ ne
      exact indicator_of_notMem (show ω ∉ (T.block (j,i)).cell from Ne.symm ne) _
    · simp
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun i _ => ok i),← integral_sub (T.integrable fin g _)
    (T.integrable fin g _)]
  simp_rw [single]

theorem telescope (fin : U.Finite) (g : State → E) :
    (∑ i : T.Index, (T.block i).delta g) =
      (∫ ω, g (T.terminal ω) ∂siteLaw critical) - g initial := by
  let f (j : ℕ) := ∫ ω, g (T.atTime j ω) ∂siteLaw critical
  rw [Fintype.sum_prod_type]
  simp_rw [T.step fin g]
  change (∑ j : Fin T.height, (f (j.val+1) - f j.val)) = f T.height - g initial
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j) T.height,Finset.sum_range_sub]
  have base : f 0 = g initial := by
    simp [f,atTime,T.starts]
  rw [base]

end Trace

end
end KiwiLean.R398.Arm.Transform.Stop
