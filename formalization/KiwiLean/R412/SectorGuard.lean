import KiwiLean.R412.SectorScheme

/-!
# R412: an observable single-end guard for the side rows

Read the gap on an incident edge starting at the end in the
current cluster. A large gap is possible only for a long edge
and a nonauxiliary point. Every other incident coordinate then
has an endpoint tie. The same guard works if the source is
replaced by any auxiliary, or the observed point by a gate.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {I : Type} {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F d R)

variable [Fintype E]

namespace Plot

variable {T} (P : T.Plot I) [Fintype X] {l m : Rays S} {c : C}

omit [Fintype X] in
def facing (T : H.Terrain S C O F d R) (c : C) (e : E) :=
  decide (T.sectors.tag (H.src e) = c)

theorem side_distance (c : C) (e : E) (x : X) :
    (P.scheme.ruler e).side (facing T c e) x =
      |(T.line e).ρ x - (T.line e).ρ (T.port (T.sectors.nearEnd c e))| := by
  let A := T.line e
  change (if facing T c e then A.ρ x else A.ρ A.right - A.ρ x) = _
  unfold facing Sectors.nearEnd
  by_cases h : T.sectors.tag (H.src e) = c
  · rw [decide_eq_true h,ite_eq_left rfl,ite_eq_left h,
      show (T.line e).ρ (T.port (H.src e)) = 0 from A.start,
      sub_zero,abs_of_nonneg (A.limits x).1]
  rw [decide_eq_false h,ite_eq_right (by decide : false ≠ true),ite_eq_right h,
    abs_sub_comm]
  exact (abs_of_nonneg (sub_nonneg.mpr (A.limits x).2)).symm

theorem short_side (he : e ∈ S) (x : X) :
    (P.scheme.ruler e).side (facing T c e) x ≤ 10*d := by
  have hh : (P.scheme.ruler e).ρ (P.scheme.ruler e).right ≤ (d:ℝ) := P.ready.short he
  have hm := (P.scheme.ruler e).bounds x
  rw [Ruler.side]
  split <;> linarith [T.unit]

theorem trigger (hc : T.sectors.atNode c e) (hx : T.tag x = c)
    (h : 10*(d:ℝ) < (P.scheme.ruler e).side (facing T c e) (T.project e x)) :
    e ∉ S ∧ ¬ T.auxiliary x ∧ T.signal e x := by
  have he : e ∉ S := fun he => (P.short_side he _).not_gt h
  subst c
  rw [P.side_distance] at h
  have hu : ¬T.auxiliary x := by
    rintro ⟨u,rfl⟩
    rw [P.ready.project_pin,T.outward_end he hc (T.peg u).symm,sub_self,abs_zero] at h
    linarith [T.unit]
  rw [project,dite_eq_right hu] at h
  exact ⟨he,hu,h⟩

omit [Fintype E] [Fintype X] in
def matchesEnd (T : H.Terrain S C O F d R) (c : C) (x y : X) :=
  T.auxiliary x ∨ T.tag y = c ∧ (T.auxiliary y ∨ x = y)

theorem guard (he : T.sectors.atNode c e) (hf : T.sectors.atNode c f) (hn : e ≠ f)
    (hm : matchesEnd T c x y)
    (h : 10*(d:ℝ) < (P.scheme.ruler f).side (facing T c f) (T.project f y)) :
    (P.scheme.ruler e).attached (T.project e x) := by
  by_cases ha : T.auxiliary x
  · exact ⟨_,P.pin e ha,.inl rfl⟩
  obtain ⟨hy,hxy⟩ := hm.resolve_left ha
  obtain ⟨hl,hu,hs⟩ := P.trigger hf hy h
  obtain rfl := hxy.resolve_left hu
  subst c
  obtain ⟨v,hv,ht⟩ := T.signal_tied hl hf he hn hs
  rw [project,dite_eq_right ha]
  exact ⟨_,P.is_end hv,.inr ht⟩

theorem side_guard [Fintype I] [Nonempty I] {x₁ y₁ x₂ y₂ : X}
    (he : T.sectors.atNode c e) (hf : T.sectors.atNode c f) (hn : e ≠ f)
    (hu : matchesEnd T c x₁ y₁) (hv : matchesEnd T c x₂ y₂) :
    P.scheme.sheet.SidePair (P.ready.plan.leg e x₁ x₂) (P.ready.plan.leg f y₁ y₂) :=
  ⟨facing T c f,P.guard he hf hn hu,P.guard he hf hn hv⟩

end Plot

end Terrain
end Diagram
end KiwiLean.R412.Routing
