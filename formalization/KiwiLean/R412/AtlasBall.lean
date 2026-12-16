import KiwiLean.R412.LocalZero

/-!
# R412: actual label balls require at most two tags

If two distinct links could be used from the same vertex in a
label, one pins the other's coarse coordinate near a gate,
contradicting the two-sided collar test. In particular, if a
label is not contained in a support then all label points in
that support give exactly the same tied projection.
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
  (P : R.Tracks) (H : R.LocalTests) (U : R.Pins) (K : R.Collars)

namespace Tracks

include P H U K

theorem single_exit (hxy : gd R.graph x y ≤ 2*R.radius)
    (hxz : gd R.graph x z ≤ 2*R.radius)
    (hy : R.atlas.tag x ≠ R.atlas.tag y) (hz : R.atlas.tag x ≠ R.atlas.tag z) :
    R.atlas.tag y = R.atlas.tag z := by
  obtain ⟨l,hl,_,_⟩ := (H.near _ _ hxy).resolve_left hy
  obtain ⟨k,hk,hp,_⟩ := (H.near _ _ hxz).resolve_left hz
  have he : R.atlas.tag (R.atlas.gate k) = R.atlas.tag (R.atlas.gate l) :=
    (R.atlas.gate_tag k).trans (hk.1.trans (hl.1.symm.trans (R.atlas.gate_tag l).symm))
  let e := R.plan.long l
  have hu : R.atlas.gate l ∈ R.support e :=
    H.incidence.covers _ _ (.inr ⟨l,mem_filter.mpr ⟨mem_univ _,(R.atlas.gate_tag l).symm⟩,rfl⟩)
  have hv := H.same_support he.symm hu
  by_contra hn
  have hne : e ≠ R.plan.long k := by
    intro h
    have hh : l = k := H.incidence.injective (R.atlas.tag x)
      (mem_filter.mpr ⟨mem_univ _,hl.1⟩) (mem_filter.mpr ⟨mem_univ _,hk.1⟩) h
    subst k
    exact hn (hl.2.symm.trans hk.2)
  have hg := H.tied_gap (hp e (H.support_iff.mp hv) hne)
  change |(R.ruler e).ρ x - (R.ruler e).ρ (R.atlas.gate k)| ≤ 20 * R.D at hg
  have hf := P.gate_gap H hv hu (U.gate k) (U.gate l) he
  have ht := (K _ _ hxy hy l hl).1
  change 10000*R.D ≤ |(R.ruler e).ρ x-(R.ruler e).ρ (R.atlas.gate l)| at ht
  linarith [(R.ruler e).hd,abs_sub_le ((R.ruler e).ρ x)
    ((R.ruler e).ρ (R.atlas.gate k)) ((R.ruler e).ρ (R.atlas.gate l))]

theorem fixed_projection (t : X → ℝ)
    (ht : ∀ a b, (R.ruler e).tied a b → t a = t b)
    (hx : x ∈ R.support e) (hy : y ∈ R.support e) (hz : z ∉ R.support e)
    (hxz : gd R.graph x z ≤ 2*R.radius) (hyz : gd R.graph y z ≤ 2*R.radius) :
    t x = t y := by
  obtain ⟨l,hl,h⟩ := H.boundary_pin hx hz hxz
  obtain ⟨k,hk,h'⟩ := H.boundary_pin hy hz hyz
  rw [gd_sym] at hxz hyz
  have he := P.single_exit H U K hxz hyz
    (fun h => hz (H.same_support h.symm hx)) (fun h => hz (H.same_support h.symm hy))
  have hh := R.atlas.simple l k (hl.1.trans (he.trans hk.1.symm)) (hl.2.trans hk.2.symm)
  subst k
  exact (h.elim (congrArg t) (ht _ _)).trans (h'.elim (congrArg t) (ht _ _)).symm

end Tracks
end KiwiLean.R412.Routing.Scheme
