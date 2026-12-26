import KiwiLean.R404.DriveOutsideRead
import KiwiLean.R404.DriveCellProbe

/-! Single-cell test prices supplied directly by the rhombus laws.
Each menu entry may independently choose the two endpoints of
the west arc, the other terminal, and the colour. -/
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

namespace Outside
variable {U V A B L S J K : Set Site}

open KiwiLean.R404.GPSRoom KiwiLean.R404.GPSRoom.Signals

open Rhombus Rhombus.ArcRead
variable {k : ℕ} {d : ℤ} {T : Query}

def bank (k n : ℕ) (P : Rect) :=
  (fun x => Mosaic.Contact.offset k n+x) '' (stretch P n).sites

def probe (k : ℕ) (T : Query) (n : ℕ) :=
  test (square (odd (k*n))) (bank k n T.P) (bank k n T.Q) T.color

def ballot (k : ℕ) (T : Query) (n : ℕ) :=
  if T.color then probe k T n else (probe k T n)ᶜ

theorem read (h : T.D = board k) (n : ℕ) :
    ballot k T n = shiftConfig (Mosaic.Contact.offset k n) ⁻¹' T.vote n := by
  have eq : probe k T n =
      shiftConfig (Mosaic.Contact.offset k n) ⁻¹' Exact.link T.D T.P T.Q T.color n := by
    rw [h]
    ext ω
    constructor
    · rintro ⟨_,⟨x,p,rfl⟩,_,⟨y,q,rfl⟩,w⟩
      exact ⟨x,p,y,q,Mosaic.Contact.walk_iff.mp w⟩
    rintro ⟨x,p,y,q,w⟩
    exact ⟨_,⟨x,p,rfl⟩,_,⟨y,q,rfl⟩,Mosaic.Contact.walk_iff.mpr w⟩
  unfold ballot
  rw [eq]
  simp only [Query.vote,event,signed,Exact.link]
  split <;> rfl

theorem limit (h : T ∈ Margin.family k d x b) :
    ∃ L, Tendsto (fun n => Exact.mass (ballot k T n)) atTop (𝓝 L) := by
  obtain ⟨L,p⟩ := (Margin.prices k d x b).2 {T.vote}
    (by simp only [Finset.mem_singleton,forall_eq];exact ⟨T,h,rfl⟩)
  have eq : common {T.vote} = T.vote := by ext;simp [common]
  rw [eq] at p
  refine ⟨L,p.congr ?_⟩
  intro n
  obtain ⟨_,_,a,_⟩ := h
  have m : MeasurableSet (T.vote n) :=
    by
      have e : Query.panel (fun _ : Unit => T) = T.vote := by ext;simp [Query.panel]
      rw [← e]
      exact Query.panel_ms _ _
  rw [read a,Exact.mass,(measurePreserving_shiftConfig _ _).measureReal_preimage m.nullMeasurableSet]

theorem menu (F : Finset Query) (h : ∀ T ∈ F, ∃ d x b, T ∈ Margin.family k d x b) :
    Exchange.Priced (F.image (ballot k)) := by
  intro E m
  obtain ⟨T,t,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨_,_,_,good⟩ := h T t
  exact limit good

#print axioms menu

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
