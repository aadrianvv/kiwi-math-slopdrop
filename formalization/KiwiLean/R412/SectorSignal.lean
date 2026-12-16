import KiwiLean.R412.Grounded

/-!
# R412: the observed gap test really forces a physical ray

At a supported vertex the near end of a long edge is determined
by the label alone. Triggering its ten-unit test excludes every
other incident branch, including a tie at the attachment.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F D R)

variable [Fintype E]

omit [Fintype E] in
theorem near_tag {c : C} (h : T.sectors.atNode c e) :
    T.sectors.tag (T.sectors.nearEnd c e) = c := by
  unfold Sectors.nearEnd
  split
  · assumption
  exact h.resolve_left (by assumption)

def signal (e : E) (x : X) :=
  10*D < |(T.line e).ρ x - (T.line e).ρ (T.port (T.sectors.nearEnd (T.tag x) e))|

theorem signal_interior (he : e ∉ S) (hx : x ∈ T.core e) (h : T.signal e x) :
    T.axis e x ∈ Set.Ioo 0 (O.length e) := by
  have hc := (T.line e).limits x
  have hd : 0 < D := (T.line e).hd
  unfold signal Sectors.nearEnd at h
  split at h
  · rename_i hu
    rw [show (T.line e).ρ (T.port (H.src e)) = 0 from (T.line e).start,sub_zero,
      abs_of_nonneg hc.1] at h
    refine ⟨(T.extent hx).1.lt_of_ne ?_,T.left_proper he hu⟩
    intro ht
    have hh := (T.line e).endpoint_low x ((T.coordinate hx).trans ht.symm)
    linarith
  rename_i hv
  have hu := (show T.sectors.atNode (T.tag x) e from hx).resolve_left hv
  have hl : (T.line e).ρ x ≤ (T.line e).ρ (T.port (H.dst e)) := hc.2
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)] at h
  refine ⟨T.right_proper he hu,(T.extent hx).2.lt_of_ne ?_⟩
  intro ht
  have hh : (T.line e).ρ (T.port (H.dst e)) ≤ (T.line e).ρ x + 5*D :=
    (T.line e).endpoint_high x ((T.coordinate hx).trans ht)
  linarith

theorem signal_other (he : e ∉ S) (hx : x ∈ T.core e) (hf : x ∈ T.core f)
    (hn : f ≠ e) (h : T.signal e x) :
    (T.line f).t x = H.pinValue (T.sectors.star (T.tag x)) O.length f
      (T.sectors.nearEnd (T.tag x) e) := by
  have ht := T.signal_interior he hx h
  rw [T.coordinate hf,T.read hf (T.interior hx ht).symm (Set.Ioo_subset_Icc_self ht),
    rod,ite_eq_right hn.symm,Sectors.nearEnd]
  split
  · rfl
  exact pin_other (T.sectors.mem_star.mpr hx) hn.symm

theorem signal_pair
    (h₁ : 10000*D ≤ (T.line e).ρ x)
    (h₂ : 10000*D ≤ (T.line e).ρ (T.port (H.dst e)) - (T.line e).ρ x) :
    T.signal e x := by
  unfold signal Sectors.nearEnd
  split
  · rw [show (T.line e).ρ (T.port (H.src e)) = 0 from (T.line e).start,sub_zero]
    exact lt_of_lt_of_le (by linarith [T.unit]) (le_abs_self _)
  rw [abs_sub_comm]
  exact lt_of_lt_of_le (by linarith [T.unit]) (le_abs_self _)

end Terrain
end Diagram
end KiwiLean.R412.Routing
