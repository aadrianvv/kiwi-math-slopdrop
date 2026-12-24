import KiwiLean.R404.Dec24SpatialEq6Core
/-! An actual strictly positive common radius exists for all admissible
finite mark tuples. It stays below the chosen local input scale, away
from every marked neighbour and away from the outer exit. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter Function Metric MeasureTheory
open scoped ENNReal Topology
theorem finite_spatial_mark_margin {K u:ℝ} (Kp:0<K) (up:0<u)
    {m:ℕ} (y:Fin m→ℝ×ℝ) (hy:spatialInterior K y):
    ∃ b∈Ioo (0:ℝ) u, Pairwise (fun i j=>4*b<dist (spatialPhysicalMarks y i) (spatialPhysicalMarks y j)) ∧
       ∀i,dist (spatialPhysicalMarks y i) 0 + b<K := by
  let z:=spatialPhysicalMarks y
  have inj:Injective z:=equilateralCoordinates_injective.comp hy.1
  have far:∀i, dist (z i) 0 < K := by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [z,spatialPhysicalMarks,Fin.cons_zero,equilateralCoordinates_zero,dist_self] using Kp
    · simpa only [z,spatialPhysicalMarks,Fin.cons_succ,dist_zero_right] using hy.2 j
  let e (n:ℕ):ℝ:=1/((n:ℝ)+1)
  have lim : Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have sep : ∀ᶠ n:ℕ in atTop, ∀i j,i≠j→4*e n<dist (z i) (z j) := by
    apply eventually_all.2;intro i
    apply eventually_all.2;intro j
    by_cases ne:i=j
    · exact Eventually.of_forall (fun _ nz=>(nz ne).elim)
    have pos:0<dist (z i) (z j):=dist_pos.mpr (inj.ne ne)
    filter_upwards [lim.eventually_lt_const (div_pos pos (by norm_num : (0:ℝ)<4))] with n small _
    linarith only [small]
  have rim : ∀ᶠ n:ℕ in atTop, ∀i,dist (z i) 0 + e n<K := by
    apply eventually_all.2;intro i
    filter_upwards [lim.eventually_lt_const (sub_pos.mpr (far i))] with n small
    linarith only [small]
  obtain ⟨n,hs,hr,hu⟩:=(sep.and (rim.and (lim.eventually_lt_const up))).exists
  exact ⟨e n,⟨by dsimp only [e];positivity,hu⟩,(fun i j h=>hs i j h),hr⟩
#print axioms finite_spatial_mark_margin
end KiwiLean.R404.Triangular
end
