import KiwiLean.R412.TrackClasses

/-!
# R412: support gates are within one coarse cell of all their pins

The flat radial equality implies a 20D coarse error, independently
of the length of the edge. A support is exactly the union of its
incident tags. Thus a hop leaving it pins every overlapping coordinate
to its source gate. No hidden target positions enter these arguments.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {x y z : X} {l k : L} {e : E}
  (P : R.Tracks) (H : R.LocalTests) (U : R.Pins)

namespace LocalTests

include H

theorem support_iff : x ∈ R.support e ↔ R.plan.incident x e := by
  refine ⟨fun hx => ?_,H.incidence.covers x e⟩
  rcases H.situated e with ⟨l,he,_,_,hp⟩|⟨c,hc,hp⟩
  · rcases hp x hx with h|h
    · exact .inr ⟨l,mem_filter.mpr ⟨mem_univ _,h.symm⟩,he⟩
    exact .inr ⟨R.atlas.rev l,mem_filter.mpr
      ⟨mem_univ _,(R.atlas.src_rev l).trans h.symm⟩,(R.plan.reverse l).trans he⟩
  left
  rw [show R.atlas.tag x = c from hp x hx]
  exact hc

theorem same_support (ht : R.atlas.tag x = R.atlas.tag y) (hx : x ∈ R.support e) :
    y ∈ R.support e := by
  rw [H.support_iff,StarPlan.incident,← ht]
  exact H.support_iff.mp hx

theorem tied_gap (h : x = y ∨ (R.ruler e).tied x y) :
    |(R.ruler e).ρ x-(R.ruler e).ρ y| ≤ 20*R.D := by
  rcases h with rfl|h
  · rw [sub_self,abs_zero]; positivity
  have he := H.flats e x y h
  let r := R.ruler e
  have hb (z : X) : r.ρ z/R.D - 20 ≤ R.sheet.radial e z ∧
      R.sheet.radial e z ≤ r.ρ z/R.D :=
    Coarse.radial_bounds r.hd (r.bounds z).1 (r.bounds z).2
  have hh : |r.ρ x/R.D - r.ρ y/R.D| ≤ 20 :=
    abs_le.mpr ⟨by linarith [hb x,hb y],by linarith [hb x,hb y]⟩
  rw [← sub_div,abs_div,abs_of_pos r.hd] at hh
  exact (div_le_iff₀ r.hd).mp hh

theorem boundary_pin (hx : x ∈ R.support e) (hy : y ∉ R.support e)
    (hd : gd R.graph x y ≤ 2*R.radius) :
    ∃ k, R.atlas.path x y (.single k) ∧
      (x = R.atlas.gate k ∨ (R.ruler e).tied x (R.atlas.gate k)) := by
  obtain ⟨k,hk,hp,_⟩ := (H.near _ _ hd).resolve_left (fun h => hy (H.same_support h hx))
  refine ⟨k,hk,hp e (H.support_iff.mp (H.same_support ((R.atlas.gate_tag k).trans hk.1).symm hx)) ?_⟩
  intro he
  exact hy (H.incidence.covers y e (.inr ⟨R.atlas.rev k,mem_filter.mpr
    ⟨mem_univ _,(R.atlas.src_rev k).trans hk.2⟩,(R.plan.reverse k).trans he.symm⟩))

theorem radius_ge : (R.D:ℝ) ≤ R.radius := by
  rw [R.radius_eq]
  have h : (1:ℝ) ≤ R.Δ := by exact_mod_cast H.delta
  exact le_mul_of_one_le_left (by positivity) (by linarith)

end LocalTests

namespace Tracks

include P H

theorem gate_gap (hx : x ∈ R.support e) (hy : y ∈ R.support e)
    (h : R.aux x) (h' : R.aux y) (ht : R.atlas.tag x = R.atlas.tag y) :
    |(R.ruler e).ρ x-(R.ruler e).ρ y| ≤ R.D := by
  have h₀ := P.cluster _ _ h h' ht
  exact (H.coarse _ _ (by linarith [H.radius_ge] : gd R.graph x y ≤ 2*R.radius) e hx hy).trans h₀

end Tracks
end KiwiLean.R412.Routing.Scheme
