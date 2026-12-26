import KiwiLean.R404.DriveCellRoute

/-! Each successful route depends on finitely many entries in the
array of boundary traces. Hence each positive route test is open
and every signed finite panel is measurable under the product law. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {G : Records} {a : Sheets}

open Relation
variable {V : Set Site}

theorem through.nearby (h : through n G c b x y) :
    ∀ᶠ H in 𝓝 G, through n H c b x y := by
  let f := fun H : Records => H c b (-base n c + x) (-base n c + y)
  have cont : Continuous f := by unfold f;fun_prop
  exact cont.continuousAt.eventually ((isOpen_discrete ({true} : Set Bool)).eventually_mem h)

theorem route.nearby (h : route n G V b x y) :
    ∀ᶠ H in 𝓝 G, route n H V b x y := by
  obtain ⟨m,e,w⟩ := h
  induction w with
  | refl => exact (through.nearby e).mono fun _ h => route.refl m h
  | @tail y z _ edge ih =>
    obtain ⟨v,j,adj|⟨c,sub,t⟩⟩ := edge
    · filter_upwards [ih,through.nearby j] with H r h
      exact r.edge adj v h
    filter_upwards [ih,through.nearby j,t.nearby] with H r h ht
    exact r.jump sub ht v h

def crossing (n : ℕ) (D P Q : Rect) (b : Bool) :=
  {G : Records | ∃ x ∈ (stretch P n).sites, ∃ y ∈ (stretch Q n).sites,
    route n G (stretch D n).sites b x y}

theorem visible (n : ℕ) (D P Q : Rect) (b : Bool) : IsOpen (crossing n D P Q b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro G ⟨x,p,y,q,w⟩
  exact w.nearby.mono fun H h => ⟨x,p,y,q,h⟩

def vote (n : ℕ) (T : Query) :=
  let A := crossing n T.D T.P T.Q T.color
  if T.color then A else Aᶜ

def panel (n : ℕ) (F : ι → Query) : Set Records := ⋂ i, vote n (F i)

set_option synthInstance.maxSize 512 in
theorem panel_measurable [Fintype ι] (n : ℕ) (F : ι → Query) :
    MeasurableSet (panel n F) := by
  apply MeasurableSet.iInter
  intro i
  simp only [vote]
  split
  · exact (visible ..).measurableSet
  exact (visible ..).measurableSet.compl

#print axioms panel_measurable

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
