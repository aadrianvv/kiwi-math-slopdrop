import KiwiLean.R404.RingRoughPaintGap

/-! For almost every marked center, the physical outer walls do
not coincide with the center coordinates or with an opposite wall.
This includes ties between the two different coordinate axes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {γ e : ℝ} {k : ℕ}

def axial (z : ℝ × ℝ) : Finset ℝ := {z.1,z.2}

theorem diff_off (gp : 0 < γ) (c : ℝ) :
    ∀ᵐ z : ℝ × ℝ, (z.2-z.1)*γ ≠ c := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (show Measurable (fun z : ℝ × ℝ => (z.2-z.1)*γ) by fun_prop)
      (measurable_const (a:=c))).compl).mpr
  apply Eventually.of_forall
  intro x
  have off : ∀ᵐ y : ℝ, y ∉ ({c/γ+x} : Set ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [off] with y h eq
  exact h ((sub_eq_iff_eq_add).mp ((eq_div_iff gp.ne').mpr eq))

theorem axial_off (gp : 0 < γ) {c : ℝ} (cp : 0 < c) :
    ∀ᵐ z : ℝ × ℝ, ∀ x ∈ axial z, ∀ y ∈ axial z, (y-x)*γ ≠ c := by
  filter_upwards [diff_off gp c,diff_off gp (-c)] with z u v
  simp only [axial,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  exact ⟨⟨by simpa using cp.ne,u⟩,fun eq => v (by linarith),by simpa using cp.ne⟩

def SafeAxis (γ e : ℝ) (z : ℝ × ℝ) :=
  FacesApart γ e (axial z) ∧
    ∀ x ∈ axial z, ∀ i : ↥(axial z) × Bool, x*γ ≠ faceLevel γ e i

theorem safe_axis (gp : 0 < γ) (ep : 0 < e) (k : ℕ) :
    ∀ᵐ y : Tuple k, ∀ j, SafeAxis γ e (y j) := by
  have both : ∀ᵐ z : ℝ × ℝ, SafeAxis γ e z := by
    filter_upwards [axial_off gp ep,axial_off gp (show 0 < 2*e by positivity)] with z a b
    constructor
    · intro x hx y hy eq
      exact b x hx y hy (by linarith)
    rintro x hx ⟨⟨y,hy⟩,_ | _⟩ eq
    · change x*γ = y*γ-e at eq
      exact a x hx y hy (by linarith)
    change x*γ = y*γ+e at eq
    exact a y hy x hx (by linarith)
  apply ae_all_iff.mpr
  intro i
  exact (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin k => (MeasureTheory.volume : Measure (ℝ × ℝ))) i).ae both

#print axioms safe_axis
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
