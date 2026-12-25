import KiwiLean.R420.CircuitSegmentTransport
import KiwiLean.R420.CircuitSimpleNeighborhood
import Mathlib.Analysis.Normed.Module.Connected

/-! # The angular real chamber theorem without any ordinary-support assumption

Move both positive simple endpoint supports inside their genuine open
simple neighborhoods to avoid even inactive zero circuit equations.
Resolve the finite generic support path by the actual local circuit
comparison, transport back on a simple neighborhood of the target.
The only inductive hypothesis is lower-dimensional polytopal HR. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Metric Module Filter Set
open scoped Topology
set_option autoImplicit false
universe w
variable {V : Type w} [Fintype V] [DecidableEq V] {d e : ℕ} {θ : Fin d→V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

theorem actual_support_transport (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (edge : e+1=d) (big : 2≤d) (lower : HRIn.{w} e) (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (a b : V→ℝ) (sa : SimplePositive θ a) (sb : SimplePositive θ b) (pa : GoodAt R a) : GoodAt R b := by
  classical
  obtain ⟨c,norm,distinct,eqs⟩ := realized_equations R dim
  let f := fun i=>equation (c i)
  have nz (i : FullCircuits V d) : ∃x,f i x≠0 := by
    obtain ⟨w,n⟩ := norm i
    refine ⟨Pi.single w 1,?_⟩
    change equation (c i) (Pi.single w 1)≠0
    simp [equation_val,value,Pi.single_apply,ite_mul,n.one]
  have near (x : V→ℝ) (sx : SimplePositive θ x) :
      ∃y,ordinary f y ∧ y∈positiveSupport ∧ (GoodAt R x ↔ GoodAt R y) := by
    have open_ : ∀ᶠ u in 𝓝 x,SimplePositive θ u := by
      filter_upwards [DualPivot.allsimple_open_at R dim x sx.2,positiveSupport_open.mem_nhds sx.1] with u hu pu
      exact ⟨pu,hu⟩
    obtain ⟨ε,hε,small⟩ := Metric.mem_nhds_iff.mp open_
    have xc : x∈ball x ε := Metric.mem_ball_self hε
    obtain ⟨y,yb,oy⟩ := generic_dual_in_open f nz isOpen_ball xc
    have conn : IsPreconnected (ball x ε) := isPreconnected_ball
    refine ⟨y,oy,(small yb).1,?_,?_⟩
    · exact good_on_simple_family R dim edge lower _ conn center (fun _ hu=>(small hu).1)
        (fun _ hu=>(small hu).2) xc yb
    exact good_on_simple_family R dim edge lower _ conn center (fun _ hu=>(small hu).1)
      (fun _ hu=>(small hu).2) yb xc
  obtain ⟨u,ou,pu,ua⟩ := near a sa
  obtain ⟨v,ov,pv,vb⟩ := near b sb
  apply vb.mpr
  exact actual_circuit_support_transfer c distinct (GoodAt R)
    (good_along_one_cut R dim edge big lower center c norm eqs)
    pu pv ou ov (ua.mp pa)

#print axioms actual_support_transport
end KiwiLean.R420.Wall
