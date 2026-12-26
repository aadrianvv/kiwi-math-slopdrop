import KiwiLean.R404.DriveCellProbe

/-! Read signed crossing events as predicates of a single boundary
table. The finite dilation and the translation of the fields are exact. -/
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

open Rhombus Rhombus.ArcRead
variable {k : ℕ} {a d : ℤ}

namespace Contact

def hit (k n : ℕ) (P Q : Rect) (b : Bool) :=
  {G : Table | ∃ x ∈ (stretch P n).sites, ∃ y ∈ (stretch Q n).sites,
    G b (offset k n+x) (offset k n+y) = true}

def test (k n : ℕ) (T : Query) :=
  if T.color then hit k n T.P T.Q T.color else (hit k n T.P T.Q T.color)ᶜ

theorem hit_measurable (k n : ℕ) (P Q : Rect) (b : Bool) : MeasurableSet (hit k n P Q b) := by
  let I := (stretch P n).sites × (stretch Q n).sites
  let f := fun i : I => fun G : Table => G b (offset k n+i.1.val) (offset k n+i.2.val)
  have m (i) : Measurable (f i) := by unfold f;fun_prop
  have eq : hit k n P Q b = ⋃ i, (f i) ⁻¹' {true} := by
    ext G
    rw [mem_iUnion]
    exact ⟨by rintro ⟨x,p,y,q,t⟩;exact ⟨(⟨x,p⟩,⟨y,q⟩),t⟩,
      by rintro ⟨i,t⟩;exact ⟨_,i.1.property,_,i.2.property,t⟩⟩
  rw [eq]
  exact MeasurableSet.iUnion fun i => (measurableSet_singleton true).preimage (m i)

theorem hit_iff (p : Side k P) (q : Side k Q) :
    record (odd (k*n)) ω ∈ hit k n P Q b ↔
      shiftConfig (offset k n) ω ∈ openPath (stretch (board k)) (stretch P) (stretch Q) b n := by
  simp only [hit,record,mem_ofPred_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,y,hy,_,_,w⟩
    exact ⟨x,hx,y,hy,walk_iff.mp w⟩
  rintro ⟨x,hx,y,hy,w⟩
  exact ⟨x,hx,y,hy,edge p hx,edge q hy,walk_iff.mpr w⟩

theorem test_iff {T : Query} (d : T.D = board k) (p : Side k T.P) (q : Side k T.Q) :
    record (odd (k*n)) ω ∈ test k n T ↔ shiftConfig (offset k n) ω ∈ T.vote n := by
  simp only [test,Query.vote,d,event,signed]
  split
  · exact hit_iff p q
  exact not_congr (hit_iff p q)

#print axioms test_iff

end Contact

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
