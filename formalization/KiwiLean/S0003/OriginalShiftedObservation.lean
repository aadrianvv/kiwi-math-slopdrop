import KiwiLean.S0003.ClosedObservationEpigraph
import KiwiLean.S0003.ClosedCoreShiftedResolvent
import KiwiLean.S0003.ShiftedPenaltyConvergence
/-! Read any true shifted minimizer from a closed epigraph through its unique
weak resolvent, and construct both the finite-penalty and hard-observation
resolvents using compactness of the *unpenalized* physical sublevels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter
open scoped Topology RealInnerProductSpace
variable {H J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J] {G:Set (H×ℝ)}

theorem graph_shifted_minimizer_read (h:QuadraticCore G) (R:ActualShiftedResolvent h.effectiveEnergy)
    (f:H) (w:H×ℝ) (mem:w∈closure G)
    (least:∀v∈closure G,shiftedObjective f w≤shiftedObjective f v) : w.1=R.R f := by
  let u:h.domain:=⟨w.1,w.2,mem⟩
  have asmall:h.effectiveEnergy.E u≤w.2:=csInf_le ⟨0,fun _ e=>h.closed.pos _ e⟩ mem
  have weak:h.effectiveEnergy.Weak f u:=h.effectiveEnergy.weak_of_minimum f u (by
    intro v
    exact (add_le_add asmall (le_refl (‖w.1-f‖^2))).trans (least _ (h.attained v)))
  exact congrArg Subtype.val (h.effectiveEnergy.weak_unique weak (R.weak f))

theorem observation_resolvents_exist (h:QuadraticCore G) (L:H→L[ℝ] J)
    (comp:∀a:ℝ,0≤a→IsCompact (closure {u:H|‖u‖≤a ∧ ∃s≤a,(u,s)∈closure G})) :
    Nonempty (ActualShiftedResolvent (hardObservationCore h.closed L).effectiveEnergy) ∧
    ∀n:ℕ,Nonempty (ActualShiftedResolvent (softObservationCore h.closed L n (Nat.cast_nonneg n)).effectiveEnergy) := by
  constructor
  · have hc:=hardObservationGraph_closed isClosed_closure L (G:=closure G)
    apply construct_closed_core_resolvent (hardObservationCore h.closed L) (G:=closure G)
    · rw [hc.closure_eq]; exact fun _ e=>e.1
    · exact fun _ _ e=>h.closed.pos _ e
    · exact comp
  · intro n
    let B:=softObservationGraph (closure G) L (n:ℝ)
    let k:=softObservationCore h.closed L (n:ℝ) (Nat.cast_nonneg n)
    have bc:IsClosed B:=softObservationGraph_closed isClosed_closure L _
    apply construct_closed_core_resolvent k (G:=B)
    · exact bc.closure_eq.subset
    · exact fun _ _ hz=>k.pos _ hz
    · intro a an
      apply (comp a an).of_isClosed_subset isClosed_closure
      apply closure_mono
      rintro u ⟨nu,s,sa,mem⟩
      exact ⟨nu,s-(n:ℝ)*‖L u‖^2,(sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))).trans sa,mem⟩

#print axioms graph_shifted_minimizer_read
#print axioms observation_resolvents_exist
end KiwiLean.S0003

