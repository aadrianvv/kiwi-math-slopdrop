import KiwiLean.R398.GlobalLowest
import KiwiLean.R404.QuadMarks

/-! Masks growing down from the top of a slab. The lowest
horizontal crossing in a masked board is also lowest in the whole
board because every competing lower trace misses the mask. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open RectangleCrossing

def horizontal (s : ℕ) (D : Set Site) : Set Config :=
  {ω | ∃ r : RectangleCrossing s, r.vertices ⊆ D ∧ r.allOpen ω}

def TopMask (s : ℕ) (K : Set Site) : Prop :=
  (∀ x ∈ K, sitePoint x ∈ exteriorBand s) ∧
  ∀ x ∈ K, ∃ y : Site, 3*(s:ℤ) < y.2 ∧ Walk K x y

variable {s : ℕ} {D K : Set Site} {ω : Config} {r : RectangleCrossing s}

theorem TopMask.high (h : TopMask s K) (fit : r.vertices ⊆ D \ K)
    {x : Site} (hx : x ∈ K) : sitePoint x ∈ r.upperPlane := by
  obtain ⟨y,hy,path⟩ := h.2 x hx
  have off : Disjoint K r.vertices :=
    disjoint_left.mpr fun _ k v => (fit v).2 k
  refine ⟨sitePoint y,?_,r.joinedIn_of_disjoint_walk h.1 off path⟩
  change 3*(s:ℝ) < (y.2:ℝ)
  exact_mod_cast hy

theorem TopMask.lift (h : TopMask s K) (v : ω ∈ r.onBoardLowest (D \ K)) :
    ω ∈ r.onBoardLowest D := by
  refine ⟨fun _ a => (v.1 a).1,v.2.1,?_⟩
  rintro ⟨q,fit,diff,below,all⟩
  refine v.2.2 ⟨q,?_,diff,below,all⟩
  intro x hx
  exact ⟨fit hx,fun k => below ((q.sitePoint_mem_trace_iff_vertices _).mpr hx) (h.high v.1 k)⟩

theorem TopMask.avoids (h : TopMask s K) (sp : 0 < s) (low : ω ∈ r.onBoardLowest D)
    (test : ω ∈ horizontal s (D \ K)) : Disjoint r.vertices K := by
  obtain ⟨p,fit,all⟩ := test
  obtain ⟨q,v⟩ := exists_onBoardLowest sp fit all
  rw [r.vertices_eq_of_trace_eq (onBoardLowest_unique_trace sp low (h.lift v))]
  exact disjoint_left.mpr fun _ m k => (v.1 m).2 k

theorem masked_joint {ι : Type} [Nonempty ι] {A : ι → Set Site} (sp : 0 < s)
    (h : ∀ i, TopMask s (A i)) (D : Set Site) :
    (⋂ i, horizontal s (D \ A i)) = horizontal s (D \ ⋃ i, A i) := by
  ext ω
  rw [mem_iInter]
  constructor
  · intro test
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨p,fit,all⟩ := test i
    obtain ⟨r,v⟩ := exists_onBoardLowest sp fit all
    have low := (h i).lift v
    refine ⟨r,?_,low.2.1⟩
    intro x hx
    refine ⟨low.1 hx,?_⟩
    intro hit
    obtain ⟨j,m⟩ := mem_iUnion.mp hit
    exact disjoint_left.mp ((h j).avoids sp low (test j)) hx m
  rintro ⟨r,fit,all⟩ i
  exact ⟨r,fun _ m => ⟨(fit m).1,fun k => (fit m).2 (mem_iUnion.mpr ⟨i,k⟩)⟩,all⟩

#print axioms masked_joint

end
end KiwiLean.R404.Triangular.QuadLimit
