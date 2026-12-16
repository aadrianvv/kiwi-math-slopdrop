import KiwiLean.R412.GluedIntervals

/-!
# R412: the path distance separates points

At cost below the minimum edge length, the short-component
test with no admitted edges can identify only an existing
common vertex. A second positive threshold excludes nonzero
excursions to the ends. This proves separation for the length
infimum, even when parametrizations include loops.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E Y : Type*}

namespace Diagram

namespace Glued

def slack (s : ℝ) := if s = 0 then 1 else |s|

theorem slack_pos (s : ℝ) : 0 < slack s := by
  by_cases h : s = 0
  · rw [slack,ite_eq_left h]; exact one_pos
  rw [slack,ite_eq_right h]
  exact abs_pos.mpr h

theorem slack_zero {s t a : ℝ} (h : a < slack (s-t)) (hh : |s-t| ≤ a) : s = t := by
  by_contra hn
  rw [slack,ite_eq_right (sub_ne_zero.mpr hn)] at h
  exact h.not_ge hh

def clearance (s w : ℝ) := min (slack s) (slack (s-w))

theorem clearance_pos (s w : ℝ) : 0 < clearance s w :=
  lt_min (slack_pos _) (slack_pos _)

variable {H : Diagram V E} {w : E → ℝ} {P : E → ℝ → Y} {p : V → Y}
  (A : H.Glued w P p)

theorem close_tip {s t a : ℝ} {e : E} {u : V} (h : H.Tip w e t u)
    (ht : a < clearance s (w e)) (hs : |s-t| ≤ a) : s = t := by
  obtain ⟨hl,hr⟩ := lt_min_iff.mp ht
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact slack_zero (by rwa [sub_zero]) hs
  exact slack_zero hr hs

include A in
theorem separates [Fintype E] {x y : Y} (h : gauge w P x y = 0) : x = y := by
  obtain ⟨e,s,hs,rfl⟩ := A.cover x
  obtain ⟨f,t,ht,rfl⟩ := A.cover y
  obtain ⟨k,_,hk⟩ := exists_min_image (univ : Finset E) w ⟨e,mem_univ _⟩
  have hh : 0 < min (w k) (min (clearance s (w e))
      (min (clearance t (w f)) (slack (s-t)))) :=
    lt_min (A.positive _) (lt_min (clearance_pos ..) (lt_min (clearance_pos ..) (slack_pos _)))
  obtain ⟨d,hd,hj⟩ := A.approx (h.trans_lt hh)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := (show d < w k ∧ d < clearance s (w e) ∧
      d < clearance t (w f) ∧ d < slack (s-t) by simpa only [lt_min_iff] using hd)
  have he (l : E) (_ : l ∉ (∅ : Finset E)) := h₀.trans_le (hk _ (mem_univ l))
  rcases A.aligned.journey A.cover hj he hs ht rfl rfl with
    ⟨rfl,hs'⟩|⟨u,v,a,b,ha,hb,hc,hl⟩
  · rw [slack_zero h₃ hs']
  rw [close_tip ha h₁ (by linarith [abs_nonneg (t-b)]),
    close_tip hb h₂ (by linarith [abs_nonneg (s-a)]),A.at_tip ha,A.at_tip hb,hc.empty]

@[instance_reducible] def metric [Fintype E] : MetricSpace Y where
  dist := gauge w P
  dist_self := A.refl
  dist_comm := A.swap
  dist_triangle := A.triangle
  eq_of_dist_eq_zero := A.separates

end Glued
end Diagram
end KiwiLean.R412.Routing
