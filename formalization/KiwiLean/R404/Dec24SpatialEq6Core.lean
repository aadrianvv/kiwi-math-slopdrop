import KiwiLean.R404.Dec24SpatialPathCore
import KiwiLean.R404.TriangularSpatialRounding
import KiwiLean.R404.TriangularMultipointLimitInputs

/-! Literal rounded spatial marks and ordinary/coupling Eq(6) interfaces,
without the subsequent dominated-convergence theorem. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped ENNReal NNReal Classical Real BigOperators Topology
namespace KiwiLean.R404.Triangular
def spatialInterior {m : ℕ} (K : ℝ) (y : Fin m → ℝ×ℝ) : Prop :=
  Injective (Fin.cons (0:ℝ×ℝ) y) ∧ ∀ i, ‖equilateralCoordinates (y i)‖ < K

def spatialPhysicalMarks {m : ℕ} (y : Fin m → ℝ×ℝ) (i : Fin (m+1)) : PhysicalPlane :=
  equilateralCoordinates (Fin.cons (α := fun _ => ℝ×ℝ) 0 y i)

def NearCriticalSpatialPath.rounded {lam : ℝ} (P : NearCriticalSpatialPath lam)
    {m : ℕ} (y : Fin m → ℝ×ℝ) : NearCriticalMultipointPath (spatialPhysicalMarks y) 0 lam where
  p := P.p
  points R := Fin.cons 0 (fun i => latticeFloorSite R (y i))
  anchored R := Fin.cons_zero _ _
  boundedRounding := by
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := dist_scaledEquilateral_floor_le hR (0:ℝ×ℝ)
      simpa only [spatialPhysicalMarks,Fin.cons_zero,latticeFloorSite_zero] using h
    · simpa only [spatialPhysicalMarks,Fin.cons_succ] using dist_scaledEquilateral_floor_le hR (y j)
  parameter := P.parameter
  parameter_limit := P.parameter_limit
  parameter_eq := P.parameter_eq

/-- Only the explicit prior/coupling inputs to Eq. (6) are required
at each distinct interior tuple. The normalization, bounded lattice
rounding, null sets and dominated convergence are discharged here. -/
def SpatialEq6Inputs {σ : Type*} {lam : ℝ} (P : σ → NearCriticalSpatialPath lam)
    {m : ℕ} (K : ℝ) (y : Fin m → ℝ×ℝ) : Prop :=
  ∃ (b c C : ℝ) (q Karm : ℝ≥0), 0 < b ∧ 0 < c ∧ 0 ≤ C ∧
    Pairwise (fun i j => 4*b < dist (spatialPhysicalMarks y i) (spatialPhysicalMarks y j)) ∧
    (∀ i, dist (spatialPhysicalMarks y i) 0 + b < K) ∧ 0 < q ∧ q < 1 ∧ 1 ≤ Karm ∧
    LocatedMicroscopicArmBound (fun j => (P j).rounded y) b c C ∧
    MultipointOrdinaryInputs (fun j => (P j).rounded y) b q Karm ∧
    MultipointMacroDiskLimits (fun j => (P j).rounded y) K


end KiwiLean.R404.Triangular
end
