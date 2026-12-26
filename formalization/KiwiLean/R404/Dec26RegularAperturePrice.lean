import KiwiLean.R404.Dec26OpenPairRead
import KiwiLean.R404.Dec26JointAdaptiveOpenPorts
import KiwiLean.R404.Dec26FinitePanelDisagreement

/-! No chosen rational aperture has to be a continuity value.
For each finite observable it suffices to find *one* vector of
positive widths in each neighbourhood of zero, with independent
choices for each terminal. All events are unconditioned. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical

theorem finite_prices_from_arbitrarily_thin_ports {I:Type*}[Fintype I](Q:I→Query)
    (accept:(I→Bool)→Prop)
    (good:∀h:ℝ,0<h→∃p q:I→ℝ,(∀i,0<p i ∧ p i≤h ∧ 0<q i ∧ q i≤h) ∧
      ∃L:ℝ,Tendsto (fun n=>(siteLaw critical).real
        {x|accept (fun i=>decide (x∈(Q i).openAt (p i) (q i) n))}) atTop (𝓝 L)):
    ∃L:ℝ,Tendsto (fun n=>(siteLaw critical).real {x|accept
      (fun i=>decide (x∈(Q i).hit n))}) atTop (𝓝 L):=by
  choose p q size L limit using fun m:ℕ=>good (1/((m:ℝ)+1)) (by positivity)
  apply scalar_limit_of_cofinal_approx _ _ (Eventually.of_forall fun m=>⟨L m,limit m⟩)
  intro ε pos
  filter_upwards [finite_every_width Q pos,eventually_gt_atTop (0:ℕ)] with m hm mp
  have pm:0<(m:ℝ):=by exact_mod_cast mp
  have fit:1/((m:ℝ)+1)≤1/(m:ℝ):=one_div_le_one_div_of_le pm (by linarith)
  filter_upwards [hm] with n info
  apply (dist_mass_le_errors (siteLaw critical) _ _).trans
  refine (measureReal_mono (s₂:=⋃i,(Q i).envelope m n) ?_).trans info.1
  intro x diff
  by_contra safe
  have eq:(fun i=>decide (x∈(Q i).hit n))=
    (fun i=>decide (x∈(Q i).openAt (p m i) (q m i) n)):=by
    funext i
    obtain ⟨lp,up,lq,uq⟩:=size m i
    exact Bool.decide_congr (info.2 x safe i (Q i).colour _ _ lp (up.trans fit) lq (uq.trans fit)).symm
  change (accept (fun i=>decide (x∈(Q i).hit n)) ∧
    ¬accept (fun i=>decide (x∈(Q i).openAt (p m i) (q m i) n))) ∨
    (accept (fun i=>decide (x∈(Q i).openAt (p m i) (q m i) n)) ∧
    ¬accept (fun i=>decide (x∈(Q i).hit n))) at diff
  rw [eq] at diff
  tauto

#print axioms finite_prices_from_arbitrarily_thin_ports
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
