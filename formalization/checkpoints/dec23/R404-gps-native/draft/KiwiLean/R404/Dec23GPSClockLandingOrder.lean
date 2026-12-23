import KiwiLean.R404.Dec23GPSStarSectors
import KiwiLean.R404.TriangularClockThreads

/-! The upstream six physical clock directions start one ray before the
cyclic cells of the planar dual. Rotating the four fibers gives strictly
increasing actual clock directions and exactly the required parity. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal
open Function PlaneCell
def quadTags (a j b k : Fin 6) : Fin 4 → Fin 6 := ![a,j,b,k]
def clockDir (a j b k : Fin 6) (s n : Fin 4) : Fin 6 := quadTags a j b k (s+n)+1

private instance decBetween (a j b : Fin 6) : Decidable (cyclicBetween a j b) := by
  unfold cyclicBetween;split <;> infer_instance
private def sorted (f : Fin 4→Fin 6) : Prop := f 0<f 1 ∧ f 1<f 2 ∧ f 2<f 3
private instance decSorted (f : Fin 4→Fin 6) : Decidable (sorted f) := by unfold sorted;infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
private theorem choose_rotation : ∀ a j b k : Fin 6, a≠b → cyclicBetween a j b → cyclicBetween b k a →
    ∃ s : Fin 4, sorted (clockDir a j b k s) := by decide

theorem clock_order {a j b k : Fin 6} (ab : a≠b) (fj : cyclicBetween a j b) (bk : cyclicBetween b k a) :
    ∃s : Fin 4,StrictMono (clockDir a j b k s) := by
  obtain ⟨s,a0,a1,a2⟩:=choose_rotation a j b k ab fj bk
  refine ⟨s,Fin.strictMono_iff_lt_succ.mpr (fun n => ?_)⟩
  fin_cases n
  · exact a0
  · exact a1
  · exact a2

theorem clock_to_star (x : Site) (d : Fin 6) : x+Clock.neighbor (d+1)=starRay x d := by
  obtain ⟨x,y⟩:=x
  fin_cases d <;> simp [Clock.neighbor,starRay,Prod.ext_iff] <;> omega
theorem rotate_color (s n : Fin 4) :
    Clock.parityColor true (s+n)=Clock.parityColor (Clock.parityColor true s) n := by
  fin_cases s <;> fin_cases n <;> rfl
#print axioms clock_order
end KiwiLean.R404.Triangular.GPSLocal
