import KiwiLean.R404.FiveRoutes
import KiwiLean.R404.FiveCurves
import KiwiLean.R404.ExteriorOrder

/-! The two possible exterior quadruples force an order which
permits inward routing of all five contacts. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Nolin Nolin.Gates
open scoped Classical

variable {z : Site} {n R m h N : ℕ} {u : Fin 5 → Site} {ω : Config}

namespace Outer
variable (A : Outer n z R m ω)

private def chooseFour (v s t : Bool) : Fin 5 :=
  if s then (if t then 0 else 3) else (if t then 4 else if v then 2 else 1)

private theorem choose_colour (v s t : Bool) : kind (chooseFour v s t) = !s := by
  cases v <;> cases s <;> cases t <;> rfl

private theorem choose_corner (v s t : Bool) : corner (chooseFour v s t) = t := by
  cases v <;> cases s <;> cases t <;> rfl

private theorem choose_inj (v : Bool) : Injective (fun p : Bool × Bool => chooseFour v p.1 p.2) := by
  have check : ∀ v s t c d : Bool, chooseFour v s t = chooseFour v c d → (s,t) = (c,d) := by decide
  rintro ⟨s,t⟩ ⟨c,d⟩ eq
  exact check _ _ _ _ _ eq

def rel (i : Fin 5) := A.hit i - z

theorem radius (i : Fin 5) : latticeDist 0 (A.rel i) = R := by
  simpa only [rel,latticeDist,sub_zero] using A.edge i

theorem sep {i j : Fin 5} (diff : i ≠ j) : 2*m < latticeDist (A.rel i) (A.rel j) := by
  rw [← latticeDist_add_left z,rel,rel,add_sub_cancel,add_sub_cancel]
  exact A.apart i j diff _ (A.road _).target_mem (by rw [A.edge]; omega) _ (A.road _).target_mem

theorem alternate (np : 0 < n) (rp : 2 ≤ R) (board : boxAround z R ⊆ axisRectangle 0 0 n n)
    (v : Bool) : Deletion R A.rel kind (if v then 1 else 2) := by
  let B : Exterior n z R m ω := {
    region := fun s t => A.region (chooseFour v s t)
    wall := fun s t => A.wall (chooseFour v s t)
    hit := fun s t => A.hit (chooseFour v s t)
    side := fun s t => by simpa only [choose_corner,choose_colour,Bool.not_not] using A.side (chooseFour v s t)
    edge := fun _ _ => A.edge _
    board := fun _ _ => A.board _
    colour := fun _ _ _ hx => (A.colour _ _ hx).trans (choose_colour _ _ _)
    outer := fun _ _ => A.outer _
    road := fun _ _ => A.road _
    apart := fun s t u => A.apart (chooseFour v s t) (chooseFour v (!s) u)
      (by intro eq; have h := congrArg kind eq; rw [choose_colour,choose_colour] at h; cases s <;> contradiction) }
  obtain ⟨e,order,c,col⟩ := B.ordering np rp board
  let f (i : Fin 4) := chooseFour v (e i).1 (e i).2
  have inj : Injective f := (choose_inj v).comp e.injective
  refine ⟨by cases v <;> rfl,f,?_,order.strictMono_of_injective ?_,c,fun i =>
    (choose_colour _ _ _).trans (col i)⟩
  · intro i
    have check : ∀ v s t : Bool, chooseFour v s t ≠ if v then 1 else 2 := by decide
    exact check _ _ _
  intro i j eq
  have same : A.rel (f i) = A.rel (f j) := (rimAt_key (A.radius (f i))).symm.trans
    ((congrArg (rimAt R) eq).trans (rimAt_key (A.radius (f j))))
  by_contra diff
  have := A.sep (inj.ne diff)
  rw [same,latticeDist_self] at this
  omega

end Outer

theorem landing_cover (np : 0 < n) (board : boxAround z (4*R) ⊆ axisRectangle 0 0 n n)
    (hp : 0 < h) (large : 45*h ≤ R) (mr : m ≤ R) (sep : 1200*h < m)
    (far : 4*R ≤ N*(h/64)) {D : ℕ} (dp : 1 ≤ D) (size : 2*(4*R) ≤ 160*D*h)
    (yes : ω ∈ exterior5 n z (4*R) m) :
    ∃ j : Fin 5 → ↥(cutGrid (4*R) h D), let u := fun i => z + (j i).val
      ω ∈ landing n z (4*R) m h u ∧ Nonempty (Branch z (4*R) m h (N+1) u) := by
  obtain ⟨A⟩ := yes
  have rp : 2 ≤ 4*R := by omega
  obtain ⟨π,col,_,⟨layout⟩⟩ := sorted_layout rp A.radius (fun _ _ => A.sep)
    (by decide : (1:Fin 5) ≠ 2) (A.alternate np rp board true) (A.alternate np rp board false)
  obtain ⟨P⟩ := inside layout (by omega) mr
  choose v grid mark using fun i => cutGrid_cover size hp dp (x:=A.rel (π i))
    (by rw [A.radius]; omega) (by rw [A.radius]; omega)
  have close (i : Fin 5) : z + A.rel (π i) ∈ boxAround (z + v i) h :=
    (latticeDist_add_left z _ _).trans_le (mark i)
  refine ⟨fun i => ⟨v i,grid i⟩,⟨A,π,col,?_⟩,branch_of_inside P close hp large sep far⟩
  intro i
  simpa only [Outer.rel,add_sub_cancel] using close i

#print axioms landing_cover
end KiwiLean.R404.Triangular.Five
