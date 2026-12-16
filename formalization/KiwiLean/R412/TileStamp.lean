import KiwiLean.R412.Sectors
import KiwiLean.R412.IntervalPoints
import KiwiLean.R412.Interpolation
import KiwiLean.R412.SeamSign

/-!
# R412: the exact colours before sign corrections

A physical half-interval has the colour of its nearer end in
the order cut at the mark, not necessarily the nearest end in
the target metric. An endpoint has that endpoint's colour in
every representation, even at a junction of several intervals.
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

structure Stamps (H : Diagram V E) (S : Finset E) (C : Type*)
    (O : Host Y E) (F : Interpolation G Y) where
  sectors : H.Sectors S C
  port : V → X
  mark : E → X
  time : E → ℝ
  intrinsic : H.Intrinsic O (F.send ∘ port)
  seam : ∀ e ∉ S, 10 < time e ∧ time e + 10 < O.length e ∧
    O.atPos e (time e) = F.send (mark e)

namespace Stamps

variable (T : H.Stamps S C O F)

def side (e : E) (s : ℝ) :=
  if s ≤ T.time e then T.sectors.tag (H.src e) else T.sectors.tag (H.dst e)

theorem side_short (he : e ∈ S) (s : ℝ) :
    T.side e s = T.sectors.tag (H.src e) := by
  rw [side,T.sectors.short he,ite_self]

theorem near_tip (_ht : t ∈ Set.Icc 0 (O.length e))
    (hu : H.Tip O.length e s u) (hh : |t-s| ≤ 2) : T.side e t = T.sectors.tag u := by
  by_cases he : e ∈ S
  · rw [T.side_short he]
    rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
    · rfl
    exact T.sectors.short he
  obtain ⟨hl,hr,_⟩ := T.seam e he
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ite_eq_left (by linarith [(abs_le.mp hh).2])
  exact ite_eq_right (by linarith [(abs_le.mp hh).1])

def stamp (a : Y) :=
  T.side (O.cover a).choose (O.cover a).choose_spec.choose

theorem stamp_at (hs : s ∈ Set.Icc 0 (O.length e)) : T.stamp (O.atPos e s) = T.side e s := by
  let h := O.cover (O.atPos e s)
  rcases T.intrinsic.aligned _ _ h.choose_spec.choose_spec.1 _ _ hs h.choose_spec.choose_spec.2.symm
    with ⟨h₁,h₂⟩|⟨u,h₁,h₂⟩
  · exact congrArg₂ T.side h₁ h₂
  exact (T.near_tip h.choose_spec.choose_spec.1 h₁ (by simp)).trans
    (T.near_tip hs h₂ (by simp)).symm

theorem stamp_port [Fintype E] [Nonempty E] (hc : H.Whole) (u : V) :
    T.stamp (F.send (T.port u)) = T.sectors.tag u := by
  obtain ⟨e,he⟩ := hc.incident u
  rcases he with he|he
  · have hs : H.Tip O.length e 0 u := .inl ⟨rfl,he⟩
    have hh : (0:ℝ) ∈ Set.Icc 0 (O.length e) := ⟨le_rfl,(T.intrinsic.positive e).le⟩
    exact (congrArg T.stamp (T.intrinsic.at_tip hs).symm).trans
      ((T.stamp_at hh).trans (T.near_tip hh hs (by simp)))
  have hs : H.Tip O.length e (O.length e) u := .inr ⟨rfl,he⟩
  have hh : O.length e ∈ Set.Icc 0 (O.length e) := ⟨(T.intrinsic.positive e).le,le_rfl⟩
  exact (congrArg T.stamp (T.intrinsic.at_tip hs).symm).trans
    ((T.stamp_at hh).trans (T.near_tip hh hs (by simp)))

end Stamps
end Diagram
end KiwiLean.R412.Routing
