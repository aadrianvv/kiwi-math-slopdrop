import KiwiLean.R007.FiniteEndpointLaw
import KiwiLean.R007.NoiseVariance
import KiwiLean.R007.ActualGaussian
/-! Read the two missing independent exterior noises at the O-U endpoints:
A=(X(0)-2X'(0))/2, B=(X(T)+2X'(T))/2. The readouts have the full joint
Gram matrix with all monitored times, not only the correct marginal variances. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal RealInnerProductSpace
def leftPin (s : ℝ) : KiwiLean.P4a.Driving :=
  (1/2 : ℝ) • ((hidden 0).load s-(hidden 1).load s)
def rightPin (s : ℝ) : KiwiLean.P4a.Driving :=
  (1/2 : ℝ) • ((hidden 0).load s+(hidden 1).load s)
theorem kernel_left_pin (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    ⟪(hidden i).load (s+t),leftPin s⟫ =
      if i=0 then exp (-t/2)/2 else -exp (-t/2)/2 := by
  rw [leftPin,real_inner_smul_right,inner_sub_right,hidden_corr s ht,hidden_corr s ht]
  fin_cases i <;> simp [propagator] <;> ring
theorem kernel_right_pin (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    ⟪(hidden i).load s,rightPin (s+t)⟫ =
      if i=0 then exp (-t/2)/2 else exp (-t/2)/2 := by
  rw [rightPin,real_inner_smul_right,inner_add_right,
    ←real_inner_comm ((hidden i).load s) ((hidden 0).load (s+t)),
    ←real_inner_comm ((hidden i).load s) ((hidden 1).load (s+t)),
    hidden_corr s ht,hidden_corr s ht]
  fin_cases i <;> simp [propagator] <;> ring
theorem left_pin_norm_sq (s : ℝ) : ⟪leftPin s,leftPin s⟫ = (1/2:ℝ) := by
  rw [leftPin,real_inner_smul_left,inner_sub_left]
  change 1/2 * (⟪(hidden 0).load s,leftPin s⟫-⟪(hidden 1).load s,leftPin s⟫) = _
  have E (i : Fin 2) := kernel_left_pin s (t:=0) le_rfl i
  simp at E
  rw [E.1,E.2]
  norm_num
theorem right_pin_norm_sq (s : ℝ) : ⟪rightPin s,rightPin s⟫ = (1/2:ℝ) := by
  rw [rightPin,real_inner_smul_left,inner_add_left]
  change 1/2 * (⟪(hidden 0).load s,rightPin s⟫+⟪(hidden 1).load s,rightPin s⟫) = _
  have E (i : Fin 2) := kernel_right_pin s (t:=0) le_rfl i
  simp at E
  rw [E.1,E.2]
  norm_num
theorem pins_orthogonal (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ⟪leftPin s,rightPin (s+t)⟫ = 0 := by
  rw [leftPin,real_inner_smul_left,inner_sub_left,kernel_right_pin s ht,kernel_right_pin s ht]
  simp
theorem load_begin {T t : ℝ} (ht : t∈Icc 0 T) :
    ⟪load t,beginNoise⟫ = exp (-t/2)/2 := by
  have E : ⟪interior T t,beginNoise⟫ = 0 := interior_exterior T t false
  rw [load_split ht,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,E,
    begin_energy,←real_inner_comm (endNoise T) beginNoise,exteriors_orthogonal (ht.1.trans ht.2)]
  ring
theorem load_end {T t : ℝ} (ht : t∈Icc 0 T) :
    ⟪load t,endNoise T⟫ = exp (-(T-t)/2)/2 := by
  have E : ⟪interior T t,endNoise T⟫ = 0 := interior_exterior T t true
  rw [load_split ht,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,E,
    exteriors_orthogonal (ht.1.trans ht.2),end_energy]
  ring

#print axioms pins_orthogonal
#print axioms load_begin
#print axioms load_end
end KiwiLean.R007.Gaussian
