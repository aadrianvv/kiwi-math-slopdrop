import KiwiLean.R404.Dec23GPSSignedUnmarkedDriver
import KiwiLean.R404.Dec23GPSPhysicalCutoffError

/-! A uniform, first-arrival space-time quadrature. A site cannot be marked
twice. Disjoint physical time intervals are therefore gates of the same
uniform site clock, not independent per-bin Bernoulli variables. Their
integrated Poisson deficits are compared on a relative scale, uniformly
in the number or total mass of all retained points. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSMarks
variable {J Z : Type*} [Fintype J] [TopologicalSpace Z]

structure ClockBins (J : Type*) (T : ℝ) where
  start : J → ℝ
  stop : J → ℝ
  start0 : ∀j,0≤start j
  ordered : ∀j,start j≤stop j
  stopT : ∀j,stop j≤T
  spaced : ∀j k,j≠k → stop j≤start k ∨ stop k≤start j

def ClockBins.gate {T r : ℝ} (B : ClockBins J T) (hr : 0≤r) (j : J) : Set Bias :=
  Ioc (activatedBias r (B.start j) hr (B.start0 j))
    (activatedBias r (B.stop j) hr ((B.start0 j).trans (B.ordered j)))

omit [Fintype J] in
theorem ClockBins.unique_gate {T r : ℝ} (B : ClockBins J T) (hr : 0≤r) {j k : J} {u : Bias}
    (uj : u∈B.gate hr j) (uk : u∈B.gate hr k) : j=k := by
  by_contra ne
  rcases B.spaced j k ne with e|e
  · exact uk.1.not_ge (uj.2.trans (GPSPlane.activated_mono hr ((B.start0 j).trans (B.ordered j)) (B.start0 k) e))
  · exact uj.1.not_ge (uk.2.trans (GPSPlane.activated_mono hr ((B.start0 k).trans (B.ordered k)) (B.start0 j) e))

def ClockBins.step {T r : ℝ} (B : ClockBins J T) (hr : 0≤r) (v : J → ℝ) (u : Bias) : ℝ :=
  ∑ j, (B.gate hr j).indicator (fun _ => v j) u

theorem ClockBins.at_gate {T r : ℝ} (B : ClockBins J T) (hr : 0≤r) (v : J→ℝ) {j : J} {u : Bias}
    (uj : u∈B.gate hr j) : B.step hr v u=v j := by
  unfold step
  rw [Finset.sum_eq_single j (fun k _ ne => indicator_of_notMem (fun uk => ne (B.unique_gate hr uk uj)) _)
    (fun no => (no (Finset.mem_univ _)).elim),indicator_of_mem uj]

theorem ClockBins.outside {T r : ℝ} (B : ClockBins J T) (hr : 0≤r) (v : J→ℝ) {u : Bias}
    (miss : ∀j,u∉B.gate hr j) : B.step hr v u=0 :=
  Finset.sum_eq_zero (fun j _ => indicator_of_notMem (miss j) _)

theorem ClockBins.deficit_step {T r : ℝ} (B : ClockBins J T) (hr : 0≤r) (v : J→ℝ) (u : Bias) :
    1-Real.exp (-B.step hr v u) = B.step hr (fun j => 1-Real.exp (-v j)) u := by
  by_cases e : ∃j,u∈B.gate hr j
  · obtain ⟨j,hj⟩ := e;rw [B.at_gate hr v hj,B.at_gate hr _ hj]
  · have no := not_exists.mp e;simp only [B.outside hr _ no,neg_zero,Real.exp_zero,sub_self]

omit [Fintype J] in
theorem ClockBins.gate_width {T r : ℝ} (B : ClockBins J T) (hr : 0≤r) (j : J) :
    r*(B.stop j-B.start j)*Real.exp (-(r*T)) ≤ (volume : Measure Bias).real (B.gate hr j) ∧
      (volume : Measure Bias).real (B.gate hr j) ≤ r*(B.stop j-B.start j) := by
  let a := B.start j
  let b := B.stop j
  let v := r*(b-a)
  have nn : 0≤v := mul_nonneg hr (sub_nonneg.mpr (B.ordered j))
  have p := GPSPlane.activated_mono hr (B.start0 j) ((B.start0 j).trans (B.ordered j)) (B.ordered j)
  rw [gate,measureReal_def,unitInterval.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (show _≤_ from p))]
  change v*Real.exp (-(r*T)) ≤ (1-Real.exp (-(r*b)))-(1-Real.exp (-(r*a))) ∧ (1-Real.exp (-(r*b)))-(1-Real.exp (-(r*a))) ≤ v
  have I : Real.exp (-(r*b))*Real.exp v = Real.exp (-(r*a)) := by rw [←Real.exp_add];congr 1;dsimp [v];ring
  have J : Real.exp (-(r*a))*Real.exp (-v) = Real.exp (-(r*b)) := by rw [←Real.exp_add];congr 1;dsimp [v];ring
  have Tle : Real.exp (-(r*T))≤Real.exp (-(r*b)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (B.stopT j) hr))
  have A1 : Real.exp (-(r*a))≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr (B.start0 j)))
  have P := mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) (Real.exp_pos (-(r*b))).le
  have Q := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v)) (Real.exp_pos (-(r*a))).le
  constructor
  · nlinarith only [I,P,mul_le_mul_of_nonneg_left Tle nn]
  · nlinarith only [J,Q,mul_le_of_le_one_left nn A1]

theorem ClockBins.mass_step {T r : ℝ} (B : ClockBins J T) (hr : 0≤r) (v : J→ℝ) :
    singleMass (B.step hr v) =
      ∑j, (volume : Measure Bias).real (B.gate hr j)*(1-Real.exp (-v j)) := by
  unfold singleMass
  simp_rw [B.deficit_step hr]
  unfold step
  have mb (j) : MeasurableSet (B.gate hr j) := measurableSet_Ioc
  have I (j) : Integrable ((B.gate hr j).indicator (fun _ : Bias => 1-Real.exp (-v j))) (volume : Measure Bias) :=
    (integrable_const _).indicator (mb j)
  rw [integral_finsetSum Finset.univ (fun j _ => I j)]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_indicator_const _ (mb j),smul_eq_mul]

theorem ClockBins.mass_sandwich {T r : ℝ} (B : ClockBins J T) (hr : 0≤r) (v : J→ℝ) (nn : ∀j,0≤v j) :
    (r*∑j,(B.stop j-B.start j)*(1-Real.exp (-v j)))*Real.exp (-(r*T)) ≤ singleMass (B.step hr v) ∧
      singleMass (B.step hr v) ≤ r*∑j,(B.stop j-B.start j)*(1-Real.exp (-v j)) := by
  have nn' (j) : 0≤1-Real.exp (-v j) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn j)))
  rw [B.mass_step hr,Finset.mul_sum,Finset.sum_mul]
  constructor <;> apply Finset.sum_le_sum <;> intro j _
  · nlinarith only [mul_le_mul_of_nonneg_right (B.gate_width hr j).1 (nn' j)]
  · nlinarith only [mul_le_mul_of_nonneg_right (B.gate_width hr j).2 (nn' j)]

theorem dosage_error {x y e : ℝ} (ep : 0≤e) (xy : x≤y) (scale : y≤x*Real.exp e) :
    |Real.exp (-x)-Real.exp (-y)| ≤ Real.exp e-1 := by
  have le := Real.exp_le_exp.mpr (neg_le_neg xy)
  rw [abs_of_nonneg (sub_nonneg.mpr le)]
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
  rw [←Real.exp_add,show -x+(x-y) = -y by ring] at H
  have X := mul_le_mul_of_nonneg_right scale (Real.exp_pos (-x)).le
  have X1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at X1
  have ep' : 0≤Real.exp e-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ep)
  have D := mul_le_mul_of_nonneg_right (show Real.exp (-x)*x ≤ 1 by linarith only [X1,(Real.exp_pos (-x)).le]) ep'
  nlinarith only [H,X,D]

#print axioms ClockBins.gate_width
#print axioms ClockBins.mass_sandwich
#print axioms dosage_error
end KiwiLean.R404.Triangular.GPSMarks
