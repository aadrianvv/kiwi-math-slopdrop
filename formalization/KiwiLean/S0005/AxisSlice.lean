import KiwiLean.S0005.AxisTrace
import KiwiLean.S0005.HeatStein

/-! # Gaussian integration along a coordinate line

At least one transverse coordinate has a continuous density. Hence
almost every line misses the unique singularity of the second derivative. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory ProbabilityTheory WithLp
set_option autoImplicit false

abbrev normal (d : ℕ) := stdGaussian (Space d)
abbrev product (n : ℕ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
abbrev γ := gaussianReal 0 1

variable {n : ℕ}

theorem toSpace (n : ℕ) :
    MeasurePreserving (toLp 2) (product n) (normal n) :=
  ⟨by fun_prop,map_pi_eq_stdGaussian⟩

theorem coordinate (j : Fin n) :
    MeasurePreserving (fun z : Space n => z j) (normal n) γ := by
  refine ⟨by fun_prop,?_⟩
  rw [← (toSpace n).map_eq,Measure.map_map (by fun_prop) (toSpace n).measurable]
  exact (measurePreserving_eval (fun _ : Fin n => γ) j).map_eq

theorem no_atom (j : Fin n) (a : ℝ) : ∀ᵐ z ∂normal n, z j ≠ a :=
  (coordinate j).quasiMeasurePreserving.ae
    ((gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
      (show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a by simp [ae_iff]))

def line (i : Fin (n+1)) (p : ℝ × (Fin n → ℝ)) : Space (n+1) :=
  toLp 2 (i.insertNth p.1 p.2)

theorem split (i : Fin (n+1)) :
    MeasurePreserving (line i) (γ.prod (product n)) (normal (n+1)) :=
  (toSpace _).comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => γ) i).symm

@[simp] theorem center (i : Fin (n+1)) (t : ℝ) (p : Fin n → ℝ) :
    line i (t,p) i = t := i.insertNth_apply_same (α := fun _ => ℝ) t p

@[simp] theorem other (i : Fin (n+1)) (j : Fin n) (t : ℝ) (p : Fin n → ℝ) :
    line i (t,p) (i.succAbove j) = p j := i.insertNth_apply_succAbove (α := fun _ => ℝ) t p j

theorem line_deriv (i : Fin (n+1)) (p : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => line i (s,p)) (basis i) t := by
  have eq : (fun s => line i (s,p)) = (fun s : ℝ => line i (0,p) + s • basis i) := by
    funext s
    ext j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · simp [basis]
    simp [basis,Fin.succAbove_ne]
  rw [eq]
  simpa using ((hasDerivAt_id' t).smul_const (basis i)).const_add (line i (0,p))

theorem avoids (hn : 1 ≤ n) (i : Fin (n+1)) (z : Space (n+1)) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂product n, ∀ t : ℝ, z + r • line i (t,p) ≠ 0 := by
  let j : Fin n := ⟨0,hn⟩
  have h : ∀ᵐ x ∂γ, x ≠ -z (i.succAbove j)/r :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
      (show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ -z (i.succAbove j)/r by simp [ae_iff])
  filter_upwards [(measurePreserving_eval (fun _ : Fin n => γ) j).quasiMeasurePreserving.ae h]
    with p hp
  intro t e
  have eq := congrArg (fun w : Space (n+1) => w (i.succAbove j)) e
  simp at eq
  apply hp
  rw [eq_div_iff hr.ne']
  linarith

#print axioms avoids
end KiwiLean.S0005.Axis.Polar
