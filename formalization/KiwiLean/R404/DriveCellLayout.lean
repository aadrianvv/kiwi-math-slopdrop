import KiwiLean.R404.DriveCellJointPrices
import KiwiLean.R404.DriveCellDecision

/-! Independent rhombi may carry different query families. Within
each address use the same western endpoint, observer and color. -/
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

structure Layout (ι : Type) (k : ℕ) where
  address : ι → Site
  query : ι → Query
  edge : ∀ i, Side k (query i).P
  common : ∀ c, ∃ d x b, ∀ i, address i = c → query i ∈ Margin.family k d x b

namespace Layout
variable (L : Layout ι k)

def read (n : ℕ) (i : ι) := {G : Records | G (L.address i) ∈ test k n (L.query i)}

theorem measured (n : ℕ) (i : ι) : MeasurableSet (L.read n i) := by
  change MeasurableSet ((fun G : Records => G (L.address i)) ⁻¹' test k n (L.query i))
  apply MeasurableSet.preimage _ (measurable_pi_apply _)
  unfold test
  split
  · exact hit_measurable ..
  exact (hit_measurable ..).compl

def family (s : Finset ι) (c : Site) := s.filter (fun i => L.address i = c)

def localEvent (s : Finset ι) (n : ℕ) (c : Site) :=
  ⋂ i : L.family s c, test k n (L.query i.val)

theorem local_measurable (s : Finset ι) (n : ℕ) (c : Site) :
    MeasurableSet (L.localEvent s n c) := by
  apply MeasurableSet.iInter
  intro i
  unfold test
  split
  · exact hit_measurable ..
  exact (hit_measurable ..).compl

theorem positive (s : Finset ι) (n : ℕ) :
    Decision.positive L.read n s = Set.pi (s.image L.address : Set Site) (L.localEvent s n) := by
  ext G
  constructor
  · intro h c _
    apply mem_iInter.mpr
    intro i
    obtain ⟨m,eq⟩ := Finset.mem_filter.mp i.property
    have result : G (L.address i.val) ∈ test k n (L.query i.val) := h _ m
    rwa [eq] at result
  intro h i m
  exact mem_iInter.mp (h _ (Finset.mem_image_of_mem L.address m))
    ⟨i,Finset.mem_filter.mpr ⟨m,rfl⟩⟩

theorem priced :
    Decision.Priced (fun n => product (odd (k*n))) L.read := by
  intro s
  have one (c) : ∃ p, Tendsto (fun n => (law (odd (k*n))).real
      (L.localEvent s n c)) atTop (𝓝 p) := by
    obtain ⟨d,x,b,f⟩ := L.common c
    exact limits (F:=fun i : L.family s c => L.query i.val)
      (d:=d) (x:=x) (b:=b) (fun i => f _ (Finset.mem_filter.mp i.property).2)
      (fun i => L.edge _)
  choose p hp using one
  refine ⟨_,(tendsto_finsetProd (s.image L.address) (fun c _ => hp c)).congr ?_⟩
  intro n
  change _ = (product (odd (k*n))).real (Decision.positive L.read n s)
  rw [positive,product,measureReal_def,Measure.infinitePi_pi _ (fun c _ => L.local_measurable s n c),
    ENNReal.toReal_prod]
  rfl

#print axioms priced

end Layout

end Contact

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
