import KiwiLean.R412.OuterEnds
import KiwiLean.R412.HaloGap
import KiwiLean.R412.TerrainAxes

/-!
# R412: every compatible tag avoids the far end of its ruler

The opposite endpoint lies outside every monochromatic ball
at the prescribed observational radius. Its distance is read
on the ruler up to 5 D in the interior. An endpoint projection
can only be the close end, by deletion of that long edge from
the star.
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
theorem different (hx : T.sectors.tag u ≠ T.tag x) :
    R < gd G (T.port u) x := by
  by_contra! h
  rcases T.mixed (T.port u) with hm|⟨_,_,hm⟩
  · exact hx ((T.peg u).symm.trans (hm x (by linarith)).symm)
  have he : gd G (T.port u) (T.port u) ≤ R + 1 := by rw [gd_self]; linarith [T.radius,T.unit]
  exact ((hm _ he).2 u).not_ge he

omit [Fintype E] in
theorem separates (he : e ∉ S) : R < gd G (T.port (H.src e)) (T.port (H.dst e)) :=
  T.different (fun h => T.sectors.outside e he (h.trans (T.peg _)))

theorem left_proper (he : e ∉ S) (hx : T.sectors.tag (H.src e) = T.tag x) :
    T.axis e x < O.length e := by
  obtain ⟨f,t,ht,hf⟩ := O.cover (F.send x)
  by_cases hn : f = e
  · subst f
    rw [T.own hf ht]
    refine ht.2.lt_of_ne ?_
    rintro rfl
    have hh := T.close_tip hf (show H.Tip O.length e (O.length e) (H.dst e) from
      .inr ⟨rfl,rfl⟩) (by simp)
    exact T.sectors.outside e he (hx.trans hh)
  rw [T.read (show x ∈ T.core e from .inl hx) hf ht,
    T.sectors.rod_left he hx (T.position _ _ _ ht hf) hn]
  exact T.intrinsic.positive e

theorem right_proper (he : e ∉ S) (hx : T.sectors.tag (H.dst e) = T.tag x) :
    0 < T.axis e x := by
  obtain ⟨f,t,ht,hf⟩ := O.cover (F.send x)
  by_cases hn : f = e
  · subst f
    rw [T.own hf ht]
    refine ht.1.lt_of_ne ?_
    rintro rfl
    have hh := T.close_tip hf (show H.Tip O.length e 0 (H.src e) from
      .inl ⟨rfl,rfl⟩) (by simp)
    exact T.sectors.outside e he (hx.trans hh).symm
  rw [T.read (show x ∈ T.core e from .inr hx) hf ht,
    T.sectors.rod_right he hx (T.position _ _ _ ht hf) hn]
  exact T.intrinsic.positive e

theorem far_right (he : e ∉ S) (hx : T.sectors.tag (H.src e) = T.tag x)
    (hr : 10010*D ≤ R) :
    10000*D ≤ |(T.line e).ρ x - (T.line e).ρ (T.port (H.dst e))| := by
  have hh : R < (T.line e).ρ (T.port (H.dst e)) - (T.line e).ρ x + 5*D :=
    (T.haloAxis e).far_right (.inl hx) (T.left_proper he hx)
      (T.different (fun h => T.sectors.outside e he (hx.trans h.symm))) (T.separates he)
  rw [abs_sub_comm]
  exact le_trans (by linarith [T.unit]) (le_abs_self _)

theorem far_left (he : e ∉ S) (hx : T.sectors.tag (H.dst e) = T.tag x)
    (hr : 10010*D ≤ R) :
    10000*D ≤ |(T.line e).ρ x - (T.line e).ρ (T.port (H.src e))| := by
  have hh : R < (T.line e).ρ x + 5*D :=
    (T.haloAxis e).far_left (.inr hx) (T.right_proper he hx)
      (T.different (fun h => T.sectors.outside e he (h.trans hx.symm))) (T.separates he)
  rw [show (T.line e).ρ (T.port (H.src e)) = 0 from (T.line e).start,sub_zero]
  exact le_trans (by linarith [T.unit]) (le_abs_self _)

end Terrain
end Diagram
end KiwiLean.R412.Routing
