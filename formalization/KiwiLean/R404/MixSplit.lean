import KiwiLean.R404.PivotalRanks

/-! # Four disjoint radial paths preserve the alternation of terminal contacts -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open Real Cardy Boundary Banks KS.Hex

variable {R T : ℕ} {D : Pointed (boxAround 0 T)}

theorem angles_meet {a b c d : Contact D}
    (ab : a.angle < b.angle) (bc : b.angle < c.angle) (cd : c.angle < d.angle) :
    ¬ Split T a.x c.x b.x d.x := by
  rintro ⟨A,B,sa,sb,off,ac,bd⟩
  obtain ⟨w,sw⟩ := end_cap ac a.hit c.hit
  obtain ⟨k,sk⟩ := end_cap bd b.hit d.hit
  have dis := caps_apart off sw sk (Contact.distinct ab.ne) (Contact.distinct bc.ne)
    (Contact.distinct cd.ne) (Contact.distinct ((ab.trans bc).trans cd).ne)
  have extA := sw.trans (show unionTiles A ⊆ closure (tileRegion (boxAround 0 T)) by
    rw [← closure_tiles];exact closure_mono (tileRegion_mono sa))
  have extB := sk.trans (show unionTiles B ⊆ closure (tileRegion (boxAround 0 T)) by
    rw [← closure_tiles];exact closure_mono (tileRegion_mono sb))
  have trace := chart_trace D extA extB dis w k
  simp only [D.relative_edge] at trace
  exact opposed_traces ab.le bc.le cd.le (by linarith only [a.turn.1,d.turn.2]) trace

theorem midway {a b : Contact D} (h : a.isMid) (ne : a.x ≠ b.x) : a.angle ≠ b.angle := by
  intro eq
  obtain ⟨y,e,he⟩ := h
  have hit := b.hit
  rw [← eq,he] at hit
  rcases middle_only e.adj hit with same|same
  · exact ne same.symm
  have inside : b.x ∈ boxAround 0 T := b.rim.le
  exact e.outside (same ▸ inside)

structure Passages (R T : ℕ) (u v : Fin 4 → Site) where
  trace : Fin 4 → Set Site
  radial : ∀ i, trace i ⊆ boxAround 0 T
  stopped : ∀ i, trace i ⊆ insert (u i) (boxAround 0 R)ᶜ
  apart : Pairwise fun i j => Disjoint (trace i) (trace j)
  road : ∀ i, Walk (trace i) (u i) (v i)

namespace Passages
variable {u v : Fin 4 → Site} (P : Passages R T u v)
include P

theorem split (rt : R ≤ T) {i j k l : Fin 4} (ij : i ≠ j) (il : i ≠ l)
    (kj : k ≠ j) (kl : k ≠ l) (h : Split R (u i) (u k) (u j) (u l)) :
    Split T (v i) (v k) (v j) (v l) := by
  obtain ⟨A,B,sa,sb,off,x,y⟩ := h
  have sub : boxAround 0 R ⊆ boxAround 0 T := fun _ hz => Nat.le_trans hz rt
  let W := fun (S : Set Site) (a b : Fin 4) => S ∪ (P.trace a ∪ P.trace b)
  have mid {S : Set Site} {a b : Fin 4} (w : Walk S (u a) (u b)) :
      Walk (W S a b) (v a) (v b) :=
    ((P.road a).symm.mono (subset_union_left.trans subset_union_right)).trans
      ((w.mono subset_union_left).trans ((P.road b).mono (subset_union_right.trans subset_union_right)))
  have left {a : Fin 4} (ha : u a ∈ A) : Disjoint (P.trace a) B := by
    apply disjoint_left.mpr
    intro z hz hb
    rcases P.stopped a hz with rfl|outside
    · exact disjoint_left.mp off ha hb
    exact outside (sb hb)
  have right {a : Fin 4} (ha : u a ∈ B) : Disjoint A (P.trace a) := by
    apply disjoint_left.mpr
    intro z hz h'
    rcases P.stopped a h' with rfl|outside
    · exact disjoint_left.mp off hz ha
    exact outside (sa hz)
  refine ⟨W A i k,W B j l,union_subset (sa.trans sub) (union_subset (P.radial _) (P.radial _)),
    union_subset (sb.trans sub) (union_subset (P.radial _) (P.radial _)),?_,mid x,mid y⟩
  simp only [W,disjoint_union_left,disjoint_union_right]
  exact ⟨⟨off,left x.1,left x.target_mem⟩,
    ⟨right y.1,P.apart ij,P.apart kj⟩,right y.target_mem,P.apart il,P.apart kl⟩

end Passages
#print axioms angles_meet
#print axioms Passages.split
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
