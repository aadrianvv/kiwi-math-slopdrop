import KiwiLean.R404.DriveInsetJudge

/-! Each increasing test uses a finite portion of each table. Extend
it to arbitrary arrays measurably without imposing realizability. -/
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

namespace Inset
open White

variable {m w : ℕ}

open Disclosure Disclosure.Circuit KiwiLean.R404.GPSRoom
variable {k : ℕ} {F : ι → Query} {χ : Config} {R S : ArrayData}

theorem finite_square (m : ℕ) : (square m).Finite := by
  refine ((finite_Icc (0:ℤ) m).prod (finite_Icc (0:ℤ) m)).subset ?_
  intro x h
  simp only [square,tile,mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,
    zero_mul,zero_add,one_mul] at h
  exact ⟨⟨h.1,h.2.1.le⟩,h.2.2.1,h.2.2.2.le⟩

abbrev Window (F : ι → Query) (m : ℕ) := cells F → square m → square m → Bool

def crop (F : ι → Query) (m : ℕ) (R : ArrayData) : Window F m :=
  fun i x y => R i.val x.val y.val

theorem finite_check (h : crop F m R = crop F m S) :
    R ∈ accept F n m w χ → S ∈ accept F n m w χ := by
  rintro ⟨ω,e,l⟩
  refine ⟨ω,e,?_⟩
  intro c u x y p
  have v := (of_decide_eq_true p).2.2
  have eq := congrFun (congrFun (congrFun h ⟨c,u⟩) ⟨x,v.1.1⟩) ⟨y,v.target_mem.1⟩
  exact eq.symm.trans (l c u p)

theorem measured [Fintype ι] (F : ι → Query) (n m w : ℕ) (χ : Config) :
    MeasurableSet (accept F n m w χ) := by
  let _ := (finite_cells F).fintype
  let _ := (finite_square m).fintype
  let A := accept F n m w χ
  have eq : A = crop F m ⁻¹' (crop F m '' A) := by
    ext R
    exact ⟨fun h => ⟨R,h,rfl⟩,by rintro ⟨S,h,e⟩;exact finite_check e h⟩
  have h : Measurable (crop F m) := by unfold crop;fun_prop
  change MeasurableSet A
  rw [eq]
  exact h (Set.to_countable _).measurableSet

#print axioms measured

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
