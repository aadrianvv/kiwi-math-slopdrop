import KiwiLean.R404.MomentCells

/-! # Exact density and its fixed-coordinate expression -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

def points {k : ℕ} (γ : ℝ) (i : ℕ) (y : Tuple k) :=
  fun j => latticeFloorSite (scale γ i) (y j)

def magnify (γ : ℝ) (i : ℕ) := factor (meshRadius i) * (scale γ i)^2

def fixed {k : ℕ} (e γ : ℝ) (S : Finset Index) (B : Finset Site) (y : Tuple k) (t : ℝ) (i : ℕ) :=
  (magnify γ i)^k * prob (microRadius e (meshRadius i)) (guard S B γ t i)
    (Finset.univ.image (points γ i y))

def density (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) (η t : ℝ) (i : ℕ) :=
  let R := meshRadius i
  integrateCells (k:=k) (scale γ i) (support ⌊γ*R⌋₊ D) fun x =>
    (magnify γ i)^k * terms ⌊η*R⌋₊ (prob (microRadius e R) (guard S B γ t i)) ∅ x

theorem density_meas (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) (η t : ℝ) (i : ℕ) :
    Measurable (density e γ S B D k η t i) := by
  unfold density integrateCells
  exact Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.indicator (measurableSet_latticeTupleCell ..)

theorem density_integral (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) (η t : ℝ) (i : ℕ) :
    (∫ y, density e γ S B D k η t i y) = spacedProbe e γ S B D k η t i := by
  simp only [density,integral_cells (scale_pos γ i),spacedProbe,thin_sum,← Finset.mul_sum]
  have p := scale_pos γ i
  rw [← mul_assoc,pow_mul,← mul_pow,magnify,inv_pow,mul_left_comm,inv_mul_cancel₀
    (by positivity),mul_one]

theorem density_eq (e γ : ℝ) (S : Finset Index) (B D : Finset Site) {k : ℕ}
    (η t : ℝ) (i : ℕ) (y : Tuple k) :
    density e γ S B D k η t i y = if y ∈ domain D k ∧
      Pairwise (fun a b => ⌊η*meshRadius i⌋₊ < latticeDist (points γ i y a) (points γ i y b))
        then fixed e γ S B y t i else 0 := by
  have validEq (x : Fin k → Site) : valid ⌊η*meshRadius i⌋₊ ∅ x ↔
      Pairwise (fun a b => ⌊η*meshRadius i⌋₊ < latticeDist (x a) (x b)) := by simp [valid,close]
  unfold fixed points
  simp only [density,scale,cells_eq,terms,validEq,Finset.empty_union]
  split_ifs <;> simp_all

theorem magnify_pos (γ : ℝ) (i : ℕ) : 0 < magnify γ i :=
  mul_pos (factor_pos i) (sq_pos_of_pos (scale_pos γ i))

theorem density_nn (e γ : ℝ) (S : Finset Index) (B D : Finset Site) {k : ℕ}
    (η t : ℝ) (i : ℕ) (y : Tuple k) :
    0 ≤ density e γ S B D k η t i y := by
  rw [density_eq]
  exact ite_nonneg (mul_nonneg (pow_nonneg (magnify_pos γ i).le _) measureReal_nonneg) le_rfl

#print axioms density_integral
#print axioms density_eq
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
