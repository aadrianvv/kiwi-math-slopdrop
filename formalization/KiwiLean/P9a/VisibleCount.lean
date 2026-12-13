import KiwiLean.P9a.FrameBounds
import KiwiLean.P9a.AxisLayers
import KiwiLean.P9a.AxisLocalization
import KiwiLean.P9a.SlicePower

/-! Local hull, lattice budget and layer count simultaneously, for any
nonempty group visible from one point at a common dyadic scale. -/
namespace KiwiLean.P9a.Geometry.Frame
open Set MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {P : Poly d} (F : Frame P) (μ : Measure (Space d)) [μ.IsAddHaarMeasure]
    {s : ℝ} {n : ZVec d → Space d} {U : Finset (ZVec d)}

def Assigned (F : Frame P) (n : ZVec d → Space d) (U : Finset (ZVec d)) (s : ℝ) : Prop :=
  U ⊆ P.vertices ∧ ∀ z ∈ U, Supports (body F.g F.o P) (site F.g F.o z) (n z) ∧
    Ready (transported F.g) (n z) d (capRadius d) ((d:ℝ)^3) s

theorem visible_hull (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ capRadius d)
    (hu : F.Assigned n U s) (he : U.Nonempty) (y : Space d)
    (hy : ∀ z ∈ U, y ∈ capBall (site F.g F.o z) (n z) (capRadius d) s) :
    ∃ Q : Poly d, U ⊆ Q.vertices ∧ (Q.pts.card : ℝ) ≤ F.budget μ s ∧
      ∃ f : ZVec d →ₗ[ℤ] ℤ, f ≠ 0 ∧ ((Q.pts.image f).card : ℝ) ≤ 32*(d:ℝ)^3+1 := by
  obtain ⟨z, hz⟩ := he
  obtain ⟨hv, hr⟩ := hu.2 z hz
  have hc : Convex ℝ (body F.g F.o P) := convex_convexHull ℝ _
  obtain ⟨p, hp, hh⟩ := closest_point hc (body_compact _ _ P) ⟨_, hv.1⟩ y
  let c := focus p (site F.g F.o z) (n z) (s^2/capRadius d)
  let a := aspect d (capRadius d) s
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨Q, hq, hb⟩ := group_poly F.g F.o P hu.1
    (convex_oval (n z) a c ((1+1/(d:ℝ))*s)) (fun w hw ↦
      cap_localization hd' hs (cap_pos hd) hp hh (hu.2 w hw).1 hv (hy w hw) (hy z hz))
  have hne : Q.pts.Nonempty := ⟨z, Q.vertices_sub (hq hz)⟩
  exact ⟨Q, hq, F.packed μ hd hs hs' hv.2.1 hr Q hb,
    oval_layers F.g F.o Q hne (by exact_mod_cast hd) hs (by positivity) hr.2 hb⟩

theorem budget_one (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ capRadius d)
    (hu : F.Assigned n U s) (he : U.Nonempty) : 1 ≤ F.budget μ s := by
  obtain ⟨z, hz⟩ := he
  have hu' : F.Assigned n {z} s := by
    refine ⟨Finset.singleton_subset_iff.mpr (hu.1 hz), ?_⟩
    simpa only [Finset.mem_singleton, forall_eq] using hu.2 z hz
  obtain ⟨Q, hq, hb, _⟩ := F.visible_hull μ hd hs hs' hu' (Finset.singleton_nonempty _)
    (site F.g F.o z + capRadius d • n z) (by
      intro w hw
      rw [Finset.mem_singleton] at hw
      subst w
      exact Metric.mem_closedBall_self hs.le)
  exact le_trans (by exact_mod_cast (show 1 ≤ Q.pts.card from Finset.card_pos.mpr
    ⟨z, Q.vertices_sub (hq (Finset.mem_singleton_self _))⟩)) hb

#print axioms visible_hull
#print axioms budget_one
end
end KiwiLean.P9a.Geometry.Frame
