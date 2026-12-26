import KiwiLean.S0003.OriginalShiftedObservation
/-! All bounded nonnegative quadratic-potential resolvents converge strongly,
on the original ambient Hilbert space, to the actual zero-observation
resolvent. Neither the finite nor the limiting operator is postulated. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter
open scoped Topology RealInnerProductSpace
variable {H J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J] {G:Set (H×ℝ)}

theorem observed_strong_resolvent_limit (h:QuadraticCore G) (L:H→L[ℝ] J)
    (comp:∀a:ℝ,0≤a→IsCompact (closure {u:H|‖u‖≤a ∧ ∃s≤a,(u,s)∈closure G}))
    (R:ActualShiftedResolvent (hardObservationCore h.closed L).effectiveEnergy)
    (S:∀n:ℕ,ActualShiftedResolvent (softObservationCore h.closed L n (Nat.cast_nonneg n)).effectiveEnergy)
    (f:H): Tendsto (fun n=>(S n).R f) atTop (𝓝 (R.R f)) := by
  let P:H→ℝ:=fun x=>‖L x‖^2
  have cp:Continuous P:=L.continuous.norm.pow 2
  have pn (u:H):0≤P u:=sq_nonneg _
  have p0:P 0=0:=by simp [P]
  have nn (u:H)(s:ℝ)(hz:(u,s)∈closure G):0≤s:=h.closed.pos _ hz
  choose x xm least using fun n=>finite_shifted_penalty_minimum (closure G) isClosed_closure nn h.closed.zero comp P cp pn p0 f n
  have hard: IsClosed (hardObservationGraph (closure G) L):=hardObservationGraph_closed isClosed_closure L
  have uniq (w:H×ℝ) (wm:w∈closure G) (pw:P w.1=0)
      (lo:∀v∈closure G,P v.1=0→shiftedObjective f w≤shiftedObjective f v) : w.1=R.R f := by
    have wz:L w.1=0:=by simpa only [P,sq_eq_zero_iff,norm_eq_zero] using pw
    apply graph_shifted_minimizer_read (hardObservationCore h.closed L) R f w
      (subset_closure (show w∈hardObservationGraph (closure G) L from ⟨wm,wz⟩))
    intro v vm
    rw [hard.closure_eq] at vm
    apply lo v vm.1
    simp [P,vm.2]
  have lim:=original_shifted_penalty_converges (closure G) isClosed_closure nn h.closed.zero comp P cp pn
    p0 f (R.R f) uniq x xm least
  have eq (n:ℕ):(x n).1=(S n).R f:=by
    let B:=softObservationGraph (closure G) L (n:ℝ)
    let w:H×ℝ:=((x n).1,(x n).2+(n:ℝ)*P (x n).1)
    have bw:w∈B:=by
      change ((x n).1,(x n).2+(n:ℝ)*P (x n).1-(n:ℝ)*P (x n).1)∈closure G
      rw [add_sub_cancel_right]
      exact xm n
    change w.1=(S n).R f
    apply graph_shifted_minimizer_read (softObservationCore h.closed L n (Nat.cast_nonneg n)) (S n) f w (subset_closure bw)
    intro v vm
    have bc:IsClosed B:=softObservationGraph_closed isClosed_closure L _
    have vg:(v.1,v.2-(n:ℝ)*P v.1)∈closure G:=by
      change v∈closure B at vm
      rwa [bc.closure_eq] at vm
    have est:=least n _ vg
    change (x n).2+‖(x n).1-f‖^2+(n:ℝ)*P (x n).1≤
      v.2-(n:ℝ)*P v.1+‖v.1-f‖^2+(n:ℝ)*P v.1 at est
    change (x n).2+(n:ℝ)*P (x n).1+‖(x n).1-f‖^2≤v.2+‖v.1-f‖^2
    linarith only [est]
  exact lim.congr eq

#print axioms observed_strong_resolvent_limit
end KiwiLean.S0003

