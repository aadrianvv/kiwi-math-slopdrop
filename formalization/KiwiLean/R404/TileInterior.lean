import KiwiLean.R404.TilePair
import Mathlib.Analysis.Complex.OpenMapping

/-! Pointed Riemann maps on finite lattice domains. Neither
the existence of the conformal map nor that of its inverse is an
assumption here. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

variable {V : Set Site}

theorem maps_inside {U W : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen U) (conn : IsPreconnected U) (z : 0 ∈ U) (w : 0 ∈ W)
    (reg : interior (closure W) = W) (d : DifferentiableOn ℂ f U) (zero : f 0 = 0)
    (sub : MapsTo f U (closure W)) : MapsTo f U W := by
  rcases (d.analyticOnNhd op).is_constant_or_isOpen conn with ⟨c,h⟩|h
  · intro x hx
    rwa [h x hx,← h 0 z,zero]
  exact fun _ hx => (interior_maximal sub.image_subset (h _ Subset.rfl op)).trans reg.subset
    (mem_image_of_mem _ hx)

theorem riemann (dom : Domain V) :
    ∃ p g : ℂ → ℂ, p 0 = 0 ∧ DifferentiableOn ℂ p (tileRegion V) ∧
      BijOn p (tileRegion V) (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      LeftInvOn g p (tileRegion V) := by
  let U := tileRegion V
  have zo : 0 ∈ U := origin dom
  have zb : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have op : IsOpen U := isOpen_interior
  obtain ⟨F,h⟩ := exhaust dom
  obtain ⟨l,p,g,nb,tail,pL,pd,gL,gd⟩ := h.pair op (bounded dom)
  have pz : p 0 = 0 := tendsto_nhds_unique (pL.tendsto_at zo)
    (tendsto_const_nhds.congr fun i => (h.1 i).2.symm)
  have gz : g 0 = 0 := by
    refine tendsto_nhds_unique (gL.tendsto_at zb) (tendsto_const_nhds.congr fun i => ?_)
    have e := (h.1 i).1.inj.leftInvOn_invFunOn zo
    rw [(h.1 i).2] at e
    exact e.symm
  have psub : MapsTo p U (ball 0 1) := by
    refine maps_inside op (pathConnected dom).isConnected.isPreconnected zo zb ?_ pd pz ?_
    · rw [closure_ball _ one_ne_zero,interior_closedBall _ one_ne_zero]
    intro x hx
    exact isClosed_closure.mem_of_tendsto (pL.tendsto_at hx)
      (Eventually.of_forall fun i => subset_closure ((h.1 i).1.into hx))
  have gsub : MapsTo g (ball 0 1) U := by
    refine maps_inside isOpen_ball (convex_ball _ _).isPreconnected zb zo ?_ gd gz ?_
    · unfold U
      rw [closure_tiles]
      rfl
    intro x hx
    exact isClosed_closure.mem_of_tendsto (gL.tendsto_at hx)
      ((h.inside tail hx).mono fun _ m => subset_closure m.1)
  have inv : LeftInvOn g p U := by
    intro x hx
    have t := gL.tendsto_comp (gd.continuousOn _ (psub hx)) (psub hx)
      (by rw [isOpen_ball.nhdsWithin_eq (psub hx)];exact pL.tendsto_at hx :
        Tendsto (fun i => F i x) l (𝓝[ball 0 1] (p x)))
    exact tendsto_nhds_unique t (tendsto_const_nhds.congr fun i =>
      ((h.1 i).1.inj.leftInvOn_invFunOn hx).symm)
  refine ⟨p,g,pz,pd,⟨psub,inv.injOn,?_⟩,gd,inv⟩
  intro x hx
  refine ⟨g x,gsub hx,?_⟩
  have t := pL.tendsto_comp (pd.continuousOn _ (gsub hx)) (gsub hx)
    (by rw [op.nhdsWithin_eq (gsub hx)];exact gL.tendsto_at hx :
      Tendsto (fun i => reversed U F i x) l (𝓝[U] (g x)))
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr' ((h.inside tail hx).mono fun _ m => m.2.symm))

#print axioms riemann

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
