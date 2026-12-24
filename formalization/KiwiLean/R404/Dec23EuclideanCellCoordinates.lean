import KiwiLean.R404.TriangularEuclideanDisk
import KiwiLean.R404.TriangularVolumeTupleExpansion

/-! Primitive Euclidean chart and two genuine volume-cutoff events,
before constructing conditioned multipoint laws. This separation keeps
unconditional spatial moments independent of the nearcritical annular
coupling theorem. The definitions and their namespaces are unchanged. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set MeasureTheory
open scoped ENNReal
abbrev PhysicalPlane := EuclideanSpace ℝ (Fin 2)

def scaledEquilateral (R : ℝ) (s : Site) : PhysicalPlane := R⁻¹ • equilateral s


def euclideanJointCutoff {ι : Type*} (R K : ℝ) (x : ι → Site) : Set Config :=
  jointOrigin x ∩ {ω | EuclideanArm (K*R) ω}ᶜ


def scaledCutoffMass {ι : Type*} [Fintype ι] (p : Set.Icc (0 : ℝ) 1) (R Kcut : ℝ)
    (x : ι → Site) : ℝ :=
  R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw p).real (euclideanJointCutoff R Kcut x)

end KiwiLean.R404.Triangular
end
