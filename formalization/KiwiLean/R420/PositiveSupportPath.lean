import KiwiLean.R420.ChamberPropagation
import KiwiLean.R420.CircuitArrangement

/-! Specialization of the finite chamber propagation to the actual
finite arrangement of circuits in the open convex positive support cone. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module Set Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

def positiveSupport : Set (V→ℝ) := {t | ∀ v,0<t v}

omit [DecidableEq V] in
theorem positiveSupport_open : IsOpen (positiveSupport (V:=V)) := by
  have eq : positiveSupport (V:=V) = ⋂ v : V, {t : V→ℝ | 0<t v} := by
    ext t
    simp [positiveSupport]
  rw [eq]
  exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const (continuous_apply v)

omit [Fintype V] [DecidableEq V] in
theorem positiveSupport_convex : Convex ℝ (positiveSupport (V:=V)) := by
  intro t ht u hu α β hα hβ sum v
  change 0<α*t v+β*u v
  have a : 0<t v := ht v
  have b : 0<u v := hu v
  by_cases z : α=0
  · subst α
    simp only [zero_add] at sum
    rw [zero_mul,zero_add,sum,one_mul]
    exact b
  exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hα (Ne.symm z)) a)
    (mul_nonneg hβ b.le)

omit [DecidableEq V] in
theorem actual_circuit_support_transfer (c : FullCircuits V d → V→ℝ)
    (distinct : ∀ i j, i≠j → ∃ z, equation (c i) z=0 ∧ equation (c j) z≠0)
    (P : (V→ℝ)→Prop)
    (step : ∀ a b, a∈positiveSupport → b∈positiveSupport →
      ordinary (fun i=>equation (c i)) a → ordinary (fun i=>equation (c i)) b →
      oneWall (fun i=>equation (c i)) a b → P a → P b)
    {a b : V→ℝ} (ha : a∈positiveSupport) (hb : b∈positiveSupport)
    (oa : ordinary (fun i=>equation (c i)) a)
    (ob : ordinary (fun i=>equation (c i)) b) (pa : P a) : P b := by
  classical
  let _ : Fintype (FullCircuits V d) := Fintype.ofFinite _
  exact chamber_connected_transfer (fun i=>equation (c i)) positiveSupport positiveSupport_open
    positiveSupport_convex P distinct step ha hb oa ob pa

#print axioms actual_circuit_support_transfer
end KiwiLean.R420.Wall
