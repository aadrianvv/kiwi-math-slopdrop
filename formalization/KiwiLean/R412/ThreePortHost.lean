import KiwiLean.R412.MeasuredTiles
import KiwiLean.R412.ClusterLabels

/-!
# R412: actual metric graph after insertion of the two ports

All physical vertices have an attached source representative;
the graph realization uses exactly these positions for its
interval endpoints. Every long tile has its own marked throat
and the inverse-slope decomposition persists on all tiles.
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

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable {C : Type*} {S : Finset E} {J : ℝ} {R : H.Readout O p F D}

namespace Posts

variable {h i : ℕ} {T : Host Z E}
  {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}

variable (M : ∀ l : Long S, R.Marks l.val J) (L : H.Fold O.length S h T (fun x => z (.inl x)))
  (hj : 10*((h:ℝ)+1)*D ≤ J)

abbrev graph (H : Diagram V E) (w : E → ℝ) (S : Finset E) :=
  Incisions.split (H.stub (H.deleted w S)) S

theorem ends_long (H : Diagram V E) (w : E → ℝ) (S : Finset E)
    (l : Tripling.Seam (Long S)) :
    (graph H w S).src (.inr l) = H.port w S (l,false) ∧
    (graph H w S).dst (.inr l) = H.port w S (l,true) := by
  rcases l with ⟨l,k⟩
  have hn : l.val ∉ H.deleted w S := fun h => l.property (mem_sdiff.mp h).1
  fin_cases k
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  exact ⟨rfl,congrArg Sum.inl (H.stub_old _ hn)⟩

namespace Owners

open Spread

variable [Fintype E] {M : ∀ l : Long S, R.Marks l.val J}
  (W : Owners M B) (U : H.Prepared O F D h i S T z B)

include U in
theorem retile (hj : 10*((h:ℝ)+1)*D ≤ J) :
    ∃ T' : Host Z (Cells S),
      (graph H O.length S).Intrinsic T' (points M B) ∧
      (∀ l k, ∃ t, 10 < t ∧ t+10 < T'.length (.inr (l,k)) ∧
        T'.atPos (.inr (l,k)) t = W.embedding.send (.inl ((M l).mark (throat k)))) ∧
      Nonempty (Tracks W.embedding T' (unit h (radix h^i*D))
        (((E × E × Bool) ⊕ H.Pegs O.length S) × Cells S)) := by
  let C := cuts M U.fold hj
  obtain ⟨T',hl,hp,ht⟩ := C.target U.intrinsic
  have hv : C.point z = points M B := at_cuts M U.fold hj B
  rw [hv] at ht
  refine ⟨T',ht,?_,?_⟩
  · intro l k
    obtain ⟨h₁,h₂⟩ := margins M U.fold hj l k
    refine ⟨_,h₁,?_,?_⟩
    · rw [hl]; exact h₂
    rw [hp]
    exact seam_image M U.fold hj B l k
  obtain ⟨Q⟩ := W.tracks U
  exact C.arcs.tracks hl hp Q

end Owners
end Posts
end Diagram
end KiwiLean.R412.Routing
