import KiwiLean.R404.DriveArcSide
import KiwiLean.R404.DriveArcProbe

/-! On interior sites restricted wiring is equivalent to an
ordinary open path to the specified segment. The enlargement error
is charged to that segment alone. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {a b : ℤ} {P : Rect}

theorem reaches {l h : ℤ} {ω : Config} {x : Site}
    (run : Run true n l h) (m : x ∈ sites n) :
    x ∈ future (sites n) (column true n l h) ω ↔
      ∃ y ∈ Square.shore true n l h, Walk (sites n ∩ openSites ω) x y := by
  constructor
  · rintro ⟨z,hz,path⟩
    obtain ⟨y,v,w,e,col,out⟩ := ((walk_reverse path).stay_or_first_exit m).resolve_left
      (fun p => run.wall.out hz p.target_mem.2)
    have inside := w.target_mem.2
    exact ⟨_,(run.read inside).mp ⟨v,⟨inside,out,e⟩,col.resolve_left (fun h => out h.2)⟩,
      w.mono (V:=sites n ∩ openSites ω)
        fun _ h => ⟨h.2,(h.1.resolve_right (fun g => run.wall.out g h.2)).1⟩⟩
  rintro ⟨y,hy,w⟩
  obtain ⟨v,e,hv⟩ := (run.read w.target_mem.1).mpr hy
  have lift := w.mono (V:=(openSites ω ∩ sites n) ∪ column true n l h)
    (fun _ h => Or.inl ⟨h.2,h.1⟩)
  exact ⟨v,hv,walk_reverse (lift.tail e.adj (Or.inr hv))⟩

variable {δ : ℝ} (s : Wide δ k a b) (port : InteriorPort k P)
    (run : Run true (k*n) (lo k a (k*n)) (hi k b (k*n))) (np : 0 < n)
include s port run np

theorem hit_eq :
    hit (source k a b) (window k P) (k*n) = event (board k) P (side k a b) true n := by
  ext ω
  simp only [hit,event,signed,openPath,ite_true,Set.mem_ofPred_eq,board_sites,← s.scaled]
  constructor
  · rintro ⟨x,w,m⟩
    have pin := window_center s.kp m
    have inside := Rect.inside_sub (scale_inside port.inside n) pin
    rw [board_sites] at inside
    exact ⟨x,pin,(reaches run inside).mp w⟩
  rintro ⟨x,hx,y,hy,walk⟩
  exact ⟨x,(reaches run walk.1.1).mpr ⟨y,hy,walk⟩,center_in_window s.kp np hx⟩

theorem charged {r : ℕ} (size : r ≤ n) {e : ℝ} (tiny : 2*(e*(k*n:ℕ)) ≤ r) :
    near (source k a b) (window k P) e (k*n) \ hit (source k a b) (window k P) (k*n) ⊆
      Exact.loss (stretch (board k) n) (stretch P n) (stretch (side k a b) n) r := by
  rw [hit_eq s port run np]
  rintro ω ⟨⟨x,hx,near⟩,out⟩
  obtain ⟨w,hw,close⟩ := mem_thickening_iff.mp near
  have cmp := close_to_window s.kp hw (x:=x) (r:=r)
    ((mul_le_mul_of_nonneg_left close.le (by norm_num : (0:ℝ) ≤ 2)).trans tiny)
  obtain ⟨y,hy,walk⟩ := (reaches run (port.stays size cmp)).mp hx
  rw [s.scaled] at hy
  refine ⟨true,?_⟩
  intro eq
  apply out
  apply eq.mp
  rw [board_sites]
  exact ⟨x,cmp,y,Rect.self_grow _ _ hy,walk⟩

#print axioms charged

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
