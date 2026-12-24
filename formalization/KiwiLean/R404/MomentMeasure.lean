import KiwiLean.R404.MomentIntegral
import KiwiLean.R404.WeightedMomentWeakLimit

/-! # The mixed finite measure of the normalized critical count -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

def guard (S : Finset Index) (B : Finset Site) (γ t : ℝ) (i : ℕ) :=
  mask ⌊γ*meshRadius i⌋₊ B ⁻¹' simultaneous S t i

theorem guard_meas (S : Finset Index) (B : Finset Site) (γ t : ℝ) (i : ℕ) :
    MeasurableSet (guard S B γ t i) :=
  mask_meas _ _ (measurable_simultaneous S t i)

def volume (e γ : ℝ) (D : Finset Site) (i : ℕ) (w : Config) :=
  let R := meshRadius i
  factor R * (countCells ⌊γ*R⌋₊ (microRadius e R) D w:ℝ)

def mixed (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (t : ℝ) (i : ℕ) : FiniteMeasure ℝ :=
  ⟨((siteLaw half).restrict (guard S B γ t i)).map (volume e γ D i),inferInstance⟩

theorem volume_meas (e γ : ℝ) (D : Finset Site) (i : ℕ) : Measurable (volume e γ D i) :=
  measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (count_meas _ _ _))

theorem volume_nn (e γ : ℝ) (D : Finset Site) (i : ℕ) (w : Config) : 0 ≤ volume e γ D i w :=
  mul_nonneg (factor_pos i).le (Nat.cast_nonneg _)

theorem mixed_nonnegative (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (t : ℝ) (i : ℕ) :
    ∀ᵐ x ∂(mixed e γ S B D t i:Measure ℝ), 0 ≤ x :=
  (ae_map_iff (volume_meas e γ D i).aemeasurable measurableSet_Ici).mpr
    (Eventually.of_forall (volume_nn e γ D i))

theorem mixed_integrable (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (t : ℝ) (i k : ℕ) :
    Integrable (fun x => x^k) (mixed e γ S B D t i:Measure ℝ) := by
  apply (integrable_map_measure (by fun_prop) (volume_meas e γ D i).aemeasurable).mpr
  let R := meshRadius i
  let W := support ⌊γ*R⌋₊ D
  have int := (pool_int W (microRadius e R) k).const_mul ((factor R)^k)
  refine int.restrict.congr (Eventually.of_forall fun w => ?_)
  dsimp only [W,Function.comp_apply,volume,R]
  rw [pool_count,mul_pow]

def probe (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) (t : ℝ) (i : ℕ) :=
  let R := meshRadius i
  (factor R)^k * expand (support ⌊γ*R⌋₊ D)
    (prob (microRadius e R) (guard S B γ t i)) k ∅

theorem mixed_identity (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) (t : ℝ) (i : ℕ) :
    (∫ x, x^k ∂(mixed e γ S B D t i:Measure ℝ)) = probe e γ S B D k t i := by
  rw [show (mixed e γ S B D t i:Measure ℝ) =
    ((siteLaw half).restrict (guard S B γ t i)).map (volume e γ D i) from rfl]
  rw [integral_map (volume_meas e γ D i).aemeasurable (by fun_prop)]
  simp only [probe,expand_integral _ _ (guard_meas S B γ t i),pool_count,volume,mul_pow]
  have eq (n : ℕ) : hit ∅ n = univ := by ext;simp [hit]
  rw [eq,inter_univ,integral_const_mul]

open scoped BoundedContinuousFunction

def laplaceTest : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun x => Real.exp (-|x|)) (by fun_prop) 1 (fun _ => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (abs_nonneg _))

theorem laplace_identity (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (t : ℝ) (i : ℕ) :
    (∫ x, laplaceTest x ∂(mixed e γ S B D t i:Measure ℝ)) = laplaceValue e γ S B D t i := by
  rw [show (mixed e γ S B D t i:Measure ℝ) =
    ((siteLaw half).restrict (guard S B γ t i)).map (volume e γ D i) from rfl]
  rw [integral_map (volume_meas e γ D i).aemeasurable
    laplaceTest.continuous.aestronglyMeasurable,← integral_indicator (guard_meas ..)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have eq : laplaceTest (volume e γ D i w) = Real.exp (-(volume e γ D i w)) := by
    change Real.exp (-|volume e γ D i w|) = _
    rw [abs_of_nonneg (volume_nn ..)]
  simp only [indicator,eq]
  simp only [guard,mem_preimage,maskValue,volume,neg_mul]

#print axioms mixed_identity
#print axioms laplace_identity
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
