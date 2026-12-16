import KiwiLean.R412.JointJump
import KiwiLean.R412.ForestSearch

/-!
# R412: the observable local tests on anchor balls

Test close pairs in the graph, independently of any LP solution.
The geometry of each forest label follows by using the beginning
of the appropriate ancestor path. A single bound on nearby
supported coarse positions suffices for both graph jumps and
diameters of support-restricted labels.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Markers

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] (R : Scheme X J I B L E)

structure LocalTests : Prop extends R.Checks where
  connected : R.graph.Connected
  incidence : StarPlan.Incidence (S := R.sheet) R.plan
  situated : ∀ e, StarPlan.Situated (S := R.sheet) R.plan e
  flats : R.sheet.Flats
  delta : 1 ≤ R.Δ
  unit : 1 ≤ R.D
  norm : ∀ e, (R.ruler e).norm = 1000000*R.Δ
  near : ∀ x z, gd R.graph x z ≤ 2*R.radius → StarPlan.together (S := R.sheet) R.plan x z
  coarse : ∀ x z, gd R.graph x z ≤ 2*R.radius → ∀ e, x ∈ R.support e → z ∈ R.support e →
    |(R.ruler e).ρ x-(R.ruler e).ρ z| ≤ gd R.graph x z
  paired : ∀ x z, R.graph.Adj x z → ∀ e, x ∈ R.support e → z ∈ R.support e →
    (R.ruler e).paired.Adj x z

variable {R} (H : R.LocalTests)

omit [Fintype E] in
theorem in_ball {i : J×I×X} {x : X} (hx : x ∈ R.sheet.labels.points i) :
    gd R.graph (R.anchor i.1) x ≤ R.radius := by
  obtain ⟨p,_,_,hp⟩ := mem_descendants.mp hx
  exact Nat.cast_le.mpr (hp _ p.start_mem_support)

include H

theorem LocalTests.edge_count : (Fintype.card E:ℝ) ≤ R.b := by
  apply Nat.cast_le.mpr
  have ha := H.allowance
  unfold StarPlan.allowance at ha
  omega

theorem LocalTests.in_label {i : J×I×X} {x z : X}
    (hx : x ∈ R.sheet.labels.points i) (hz : z ∈ R.sheet.labels.points i) :
    gd R.graph x z ≤ 2*R.radius := by
  have h := gd_tri H.connected x (R.anchor i.1) z
  rw [gd_sym R.graph x (R.anchor i.1)] at h
  linarith [in_ball (R := R) hx,in_ball (R := R) hz]

theorem LocalTests.span : R.sheet.Span R.Δ := by
  intro e i _ x hx z hz
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  have hh := H.in_label hz hx
  apply (le_abs_self _).trans ((H.coarse _ _ hh e hz' hx').trans (hh.trans ?_))
  change 2*(R.radius:ℝ) ≤ 200*R.Δ*R.D
  rw [R.radius_eq]
  exact le_of_eq (by ring)

theorem LocalTests.edge_near {x z : X} (ha : R.graph.Adj x z) :
    gd R.graph x z ≤ 2*R.radius := by
  rw [gd_adj ha]
  have h : 0 < R.radius := by
    have := H.delta
    have := H.unit
    unfold radius
    positivity
  exact_mod_cast (show 1 ≤ 2*R.radius by omega)

variable [DecidableEq X] {y : Point R.sheet.size}
  {C : Clock X (J×I×X) R.M R.N R.sheet.size}
  (O : R.sheet.Aligned R.sheet.indices R.aux R.b y C)
  {W : History X R.M} {D : PseudoMetricSpace X}

theorem LocalTests.lipschitz (hw : C.Complete W) (h0 : ∀ u v, pdist (W.previous 0) u v = 0)
    (hj : R.plan.Joint O.vector R.b (C.delta W R.N) D) (x z : X) :
    pdist D x z ≤ gd R.graph x z ∧ gd R.graph x z ≤ Fintype.card X := by
  refine Sheet.metric_distance H.connected (fun u v h => ?_) x z
  have hh := H.edge_near h
  refine O.graph_step rfl H.incidence H.flats H.edge_count (by exact_mod_cast H.delta)
    H.norm hw h0 hj h (H.near u v hh) (fun e hu hv => ⟨H.paired _ _ h e hu hv,?_⟩)
  have hc := H.coarse _ _ hh e hu hv
  rw [gd_adj h] at hc
  exact hc.trans (show (1:ℝ) ≤ R.D by exact_mod_cast H.unit)

end KiwiLean.R412.Routing.Scheme
