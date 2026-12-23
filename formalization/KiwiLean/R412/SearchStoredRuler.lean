import KiwiLean.R412.SearchStoredHalo
import KiwiLean.R412.SearchRulerData

/-! Read all half-integers and the BFS parent trace for a candidate rail
from the same materialized restricted graph and its table. The construction
also agrees with the prevalidator on false and even disconnected rows:
there is no hidden track, or assumption that a guessed tag is correct. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StoredHalo
open Stretch.Cone.Run
variable {X : Type} [DecidableEq X] [Fintype X]

def climb (d : X → X → ℕ) (g : Adj X) (xs : List X) (v : X) (cost : ℕ) : ℕ → X → X × ℕ
  | 0,x => (x,1)
  | n+1,x =>
    let pr := Recovery.predecessor d g xs v x
    let t := climb d g xs v cost n (pr.1.getD x)
    (t.1,t.2+pr.2*cost+2)

theorem climb_rank (g : Adj X) (xs : List X) (dest : X) (cost t : ℕ) (z : X) :
    (climb (Recovery.distances g) g xs dest cost t z).1=Recovery.pathVertex g xs dest t z := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih => exact ih _

omit [Fintype X] [DecidableEq X] in
theorem climb_cost (d : X → X → ℕ) (g : Adj X) (xs : List X) (v : X) (cost t : ℕ) (z : X) :
    (climb d g xs v cost t z).2 ≤ 1+t*(xs.length*cost+2) := by
  induction t generalizing z with
  | zero => simp [climb]
  | succ t ih =>
    let p := Recovery.predecessor d g xs v z
    have hp : p.2 ≤ xs.length := Recovery.seek_bound ..
    have ht := ih (p.1.getD z)
    change (climb d g xs v cost t (p.1.getD z)).2+p.2*cost+2 ≤ _
    rw [Nat.succ_mul]
    have hm := Nat.mul_le_mul_right cost hp
    omega
end KiwiLean.R412.Routing.Diagram.Search.StoredHalo

namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive Stretch.Cone.Run StoredHalo
variable {X : Type} [Fintype X] [DecidableEq X] {h : ℕ} (b : Shape h)
  (g : Adj X) (xs : List X) (c : b.Clues X) (r : ℕ) (tag : b.Points (X := X) → b.Palette) (e : b.Cells)

def railDB :=
  let C := b.maskFrom tag e
  let v := b.points xs
  let G := b.augmented g c
  let db := BFSWork.allPairs G v
  (restrict G (shell db.1 C r v), (make G v C r).1)

def storedAt (z : b.Points (X := X)) : ℚ :=
  let C := b.maskFrom tag e
  let ( _ ,db) := b.railDB g xs c r tag e
  let a := Sum.inr (b.ruledFrom e)
  let f := Sum.inr (b.ruledTo e)
  let d := atPoint C a db
  ((d a z:ℚ)+d a f-d f z)/2

def storedTrip (t : ℕ) :=
  let q := b.railDB g xs c r tag e
  let U := b.points xs
  climb (ForestRead.read q.2) q.1 U (Sum.inr (b.ruledTo e)) (2*q.2.length+2*U.length+10)
    t (Sum.inr (b.ruledFrom e))

def storedLength :=
  let q := b.railDB g xs c r tag e
  (ForestRead.fetch (Sum.inr (b.ruledTo e), Sum.inr (b.ruledFrom e)) q.2).1

def storedSite (D j : ℕ) :=
  let n := b.storedLength g xs c r tag e
  b.storedTrip g xs c r tag e (if j=ProjectionAxis.intervals D n then n else j*(32*D))

variable (hx : ∀ x,x ∈ xs)
include hx

theorem railDB_true :
    let q := b.railDB g xs c r tag e
    q.1=b.routeGraph g c r tag e ∧ ForestRead.read q.2=Recovery.distances (b.routeGraph g c r tag e) := by
  intro q
  refine ⟨?_,funext fun x => funext fun y => ?_⟩
  · exact congrArg (restrict (b.augmented g c)) (shell_eq _ _ (b.points_complete hx) _ _)
  exact make_read _ _ (b.points_complete hx) _ _ y x

theorem storedAt_eq (x : b.Points (X := X)) : b.storedAt g xs c r tag e x=b.ruledAt g c r tag e x := by
  simp only [storedAt,railDB,atPoint_eq _ _ (b.points_complete hx),ruledAt]

theorem storedSite_eq (D j : ℕ) : (b.storedSite g xs c r tag e D j).1=b.siteAt g xs c r D tag e j := by
  have tab := b.railDB_true g xs c r tag e hx
  have len : b.storedLength g xs c r tag e=b.routeLength g c r tag e :=
    make_read _ _ (b.points_complete hx) _ _ _ _
  unfold storedSite storedTrip siteAt routeAt
  dsimp only
  rw [len,tab.1,tab.2,climb_rank]

#print axioms storedAt_eq
#print axioms storedSite_eq
#print axioms StoredHalo.climb_cost
end KiwiLean.R412.Routing.Diagram.Search.Shape
