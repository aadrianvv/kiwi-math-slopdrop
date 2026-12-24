import KiwiLean.R412.ReflectArc
import KiwiLean.R412.FoldTracks

/-!
# R412: the reflected host and track table

The exit inequality for different physical edges is checked
again using intrinsic journeys. Merely reflecting the formula
of the old exit bound would not suffice, since its last term
depends on both origins, even for different edges.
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
  {u v : V} {s t : ℝ} {a : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ} {x y z : X}

variable [Fintype E] {U : Type*} (A : H.Intrinsic O p) (b : E → Bool)

namespace Intrinsic

def reorient : Host Y E where
  length := O.length
  atPos := reflected b O
  lip e := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    simpa only [reflected,NNReal.coe_one,one_mul,Real.dist_eq,mirror_span] using
      lipschitzWith_iff_dist_le_mul.mp (O.lip e) (mirror b O.length e s) (mirror b O.length e t)
  cover := mirror_cover b O
  exit e s hs f t ht := by
    by_contra! h
    obtain ⟨d,hd,hj⟩ := A.approx _ _ _ h
    have hu := (mirror_aligned b A).journey (mirror_cover b O) (mirror_journey b hj)
      (S := univ) (fun k hk => (hk (mem_univ k)).elim) hs ht rfl rfl
    exact hd.not_ge hu.exit

theorem orient : (H.turn b).Intrinsic (A.reorient b) p := by
  refine ⟨⟨A.nn,?_,?_⟩,A.positive,mirror_aligned b A,?_⟩
  · intro e
    change reflected b O e 0 = _
    cases h : b e <;> simp [reflected,turn,mirror,h,A.start,A.finish]
  · intro e
    change reflected b O e (O.length e) = _
    cases h : b e <;> simp [reflected,turn,mirror,h,A.start,A.finish]
  intro y z r hr
  obtain ⟨d,hd,hj⟩ := A.approx _ _ _ hr
  exact ⟨d,hd,mirror_journey b hj⟩

def orientTracks (Q : Tracks F O D U) : Tracks F (A.reorient b) D U where
  vertices := Q.vertices
  edge := Q.edge
  pos u x := mirror b O.length (Q.edge u) (Q.pos u x)
  cover := Q.cover
  image u x h := by
    obtain ⟨hs,hh⟩ := Q.image u x h
    refine ⟨mirror_closed b hs,?_⟩
    change F.send x = reflected b O _ _
    rwa [reflected,mirror_twice]
  inverse u x hx y hy := by
    rw [mirror_span]
    exact Q.inverse u x hx y hy

end Intrinsic
end Diagram
end KiwiLean.R412.Routing
