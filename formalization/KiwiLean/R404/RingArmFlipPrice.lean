import KiwiLean.R404.RingUniformTipArms
import KiwiLean.R398.Dec23CriticalColorReversal
import KiwiLean.R404.TriangularCylinderHarris
/-! # Both colors of the same four tip faults have the same ordinary fair-law bound -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory KiwiLean.R404.Triangular
theorem arm_reads_finite (V : Set Site) (rho : Site→ℝ) (a b : ℝ) :
    ReadsColors V (arm V rho a b) := by
  intro u v same
  have eq : openSites u∩V=openSites v∩V := by
    ext x
    constructor
    · intro h
      exact ⟨(same h.2).symm.trans h.1,h.2⟩
    intro h
    exact ⟨(same h.2).trans h.1,h.2⟩
  change (∃x y,rho x≤a ∧ b≤rho y ∧ Walk (openSites u∩V) x y) ↔ _
  unfold arm
  simp only [mem_ofPred_eq]
  rw [eq]
theorem flip_arm_mass {V : Set Site} (finite:V.Finite) (rho:Site→ℝ) (a b : ℝ) :
    (siteLaw critical).real (flipColors ⁻¹' arm V rho a b) = (siteLaw critical).real (arm V rho a b) :=
  (show MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) from
    ⟨measurable_flipColors,criticalLaw_map_flip⟩).measureReal_preimage
    ((arm_reads_finite V rho a b).measurableSet finite).nullMeasurableSet
#print axioms flip_arm_mass
end KiwiLean.R398.Arm.Transform.Stop.Peel
