import KiwiLean.R404.Dec24ShapeScalarCompact
import KiwiLean.R404.TriangularCardinalityProfiles
/-! Take just the positive, leading scalar profile that the ranked R404
theorem already supplies. No pointwise lower asymptotic is postulated. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem scalar_of_ranked_leading {F:ℕ→ℝ→ℝ} (cont:∀j,Continuous (F j))(pos:∀x,0<F 0 x)
    (w:∀ H:ℝ,0≤H→∀e:ℝ,0<e→∀ᶠ n:ℕ in atTop,∀ p:Set.Icc (0:ℝ) 1,
      (1+|cardinalityParameter n p|)^H *
        |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-F 0 (cardinalityParameter n p)|≤e):ScalarLLT:=by
  refine ⟨F 0,cont 0,pos,fun e ep=>?_⟩
  filter_upwards [w 0 le_rfl e ep] with n hn p
  simpa only [Real.rpow_zero,one_mul,cardinalityParameter,parameterExponent_eq] using hn p
#print axioms scalar_of_ranked_leading
end KiwiLean.R404.Triangular.Shape
