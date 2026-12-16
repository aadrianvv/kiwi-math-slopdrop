import KiwiLean.R412.TileSectors
import KiwiLean.R412.TileStamp
import KiwiLean.R412.SingleCollar

/-!
# R412: the exact stamped tiling of the cut host

The target keeps the same underlying metric space. Every
physical junction is represented by its own auxiliary vertex.
An arbitrary filler mark for a short edge is never inspected.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram.Posts

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}
  {S : Finset E} {J : ℝ} {R : H.Readout O p F D}
  {h i : ℕ} {T : Host Z E} {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  {M : ∀ l : Long S, R.Marks l.val J}
  {W : Owners M B}
  {L : H.Fold O.length S h T (fun x => z (.inl x))}
  {hj : 10*((h:ℝ)+1)*D ≤ J}

structure Placed (W : Owners M B) (L : H.Fold O.length S h T (fun x => z (.inl x)))
    (hj : 10*((h:ℝ)+1)*D ≤ J) where
  target : Host Z (Cells S)
  length : target.length = (cuts M L hj).arcs.length
  pos : target.atPos = (cuts M L hj).arcs.atPos T.atPos
  aligned : (graph H O.length S).Intrinsic target (points M B)

theorem placed [Fintype E] (W : Owners M B) (U : H.Prepared O F D h i S T z B)
    (hj : 10*((h:ℝ)+1)*D ≤ J) : Nonempty (Placed W U.fold hj) := by
  obtain ⟨Q,hq,hq',hq''⟩ := (cuts M U.fold hj).target U.intrinsic
  rw [at_cuts M U.fold hj B] at hq''
  exact ⟨Q,hq,hq',hq''⟩

namespace Placed

variable (P : Placed W L hj)

def marks (M : ∀ l : Long S, R.Marks l.val J) : Cells S → X ⊕ H.Pegs O.length S :=
  Sum.elim (fun a => .inr (.inl (.inl (H.src a.val)))) ((H.shades S).tests M).mark

def stamps : (graph H O.length S).Stamps (Incisions.intact S)
    (Tripling.Cluster (H.Bases S) (Long S)) P.target W.embedding where
  sectors := sectors H O S
  port := Sum.inr
  mark := marks (M := M)
  time := Sum.elim (fun _ => 0) (fun s => seamTime M L hj s.1 s.2)
  intrinsic := P.aligned
  seam e he := by
    obtain ⟨⟨l,k⟩,rfl⟩ := outside_intact he
    obtain ⟨hl,hr⟩ := margins M L hj l k
    refine ⟨hl,?_,?_⟩
    · rw [P.length]; exact hr
    rw [P.pos]
    exact seam_image M L hj B l k

theorem stamp_side (l : Long S) (k : Fin 3) (t : ℝ) :
    P.stamps.side (.inr (l,k)) t =
      Tripling.side (H.shades S).links (l,k) (decide (seamTime M L hj l k < t)) := by
  change (if t ≤ seamTime M L hj l k then
    (H.shades S).peg ((graph H O.length S).src (.inr (l,k))) else
    (H.shades S).peg ((graph H O.length S).dst (.inr (l,k)))) = _
  rw [(tile_port H O S (l,k)).1,(tile_port H O S (l,k)).2]
  rcases le_or_gt t (seamTime M L hj l k) with hh|hh
  · rw [ite_eq_left hh,decide_eq_false hh.not_gt]
  rw [ite_eq_right hh.not_ge,decide_eq_true hh]

theorem tracks [Fintype E] (U : H.Prepared O F D h i S T z B) :
    Nonempty (Tracks W.embedding P.target (Spread.unit h (Spread.radix h^i*D))
      (((E × E × Bool) ⊕ H.Pegs O.length S) × Cells S)) := by
  obtain ⟨Q⟩ := W.tracks U
  exact (cuts M L hj).arcs.tracks P.length P.pos Q

end Placed
end Diagram.Posts
end KiwiLean.R412.Routing
