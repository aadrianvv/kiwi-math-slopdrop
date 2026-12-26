import KiwiLean.R033.CurveWallContact
import KiwiLean.R033.ReverseOutsideFloor
/-! The genuine physical Kac frequency interval [a,b] for arbitrary
compact time tests has an atomless wall decision, for any deterministic
bounded-below residual threshold, including those from a singular outside
law. No Cameron–Martin structure is assumed on that outside law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

theorem fresh_physical_clock_null {a b J L:ℝ}(ap:0<a)(wide:2*a≤b)(jp:0≤J)(lp:0≤L)
    (Q:PathLaw (windowKernel a b)){ι:Type}[Countable ι](t g:ι→ℝ)
    (range:∀i,t i∈Icc (log a-J) (log a+L))(lower:BddBelow (Set.range g)):
    Q.μ (touchesWall (fun i=>Q.X (t i)) g)=0:=by
  obtain ⟨G⟩:=path_exists continuous_stationary_reference
  obtain ⟨c,hc⟩:=lower
  let D:=max 0 (1-c)
  obtain ⟨p,pp,P⟩:=window_initial_strip G jp lp (le_max_left 0 (1-c))
  have h:=P ap wide Q t range
  have bound(i:ι): -D≤g i-1:=by
    have H:=hc (mem_range_self i)
    have D0:1-c≤D:=le_max_right .. 
    linarith only [H,D0]
  have q:0<Q.μ.real {z|∀i,Q.X (t i) z≤g i-1}:=
    pp.trans_le (h.trans (measureReal_mono (fun z hz i=>(hz i).trans (bound i))))
  exact gaussian_curve_null (Q.gaussian.comp_right t) (fun i=>Q.meas _) (fun i=>Q.mean _) g q

#print axioms fresh_physical_clock_null
end KiwiLean.R033
