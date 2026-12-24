# S0007 individual emitted source checkpoints (not a complete theorem)

Source objects locally emitted and fresh, full closure review pending.

## KiwiLean/S0007/WeightedComparisons.lean
SHA-256 df3e80ce6272f5279b6404aa39dbbe1762f01a10322598658b9d4cd44ced5c37

````lean
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Finite algebraic comparisons used in the eventual exact shape manuscript.
Here the matrix entries are abstract real resistances, and their graph
properties (e.g. the Rayleigh and Sherman–Morrison bounds) are explicit
hypotheses. The normalization, degree-product expansion and comparison
inequalities are derived, not assumed.
-/

open scoped BigOperators
namespace KiwiLean.S0007
noncomputable section
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

def weightMass (d : V → ℝ) : ℝ := ∑ i, d i

def weightSum (d e : V → ℝ) (R : V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, d i * e j * R i j

def weightedNumerator (d : V → ℝ) (R : V → V → ℝ) : ℝ :=
  weightSum d d R / 2

def weightedK (d : V → ℝ) (R : V → V → ℝ) : ℝ :=
  weightedNumerator d R / weightMass d

def pointWeight (x : V) : V → ℝ :=
  fun i ↦ if i = x then 1 else 0

def fromPoint (d : V → ℝ) (R : V → V → ℝ) (x : V) : ℝ :=
  ∑ j, d j * R x j

theorem weightMass_add (d e : V → ℝ) : weightMass (d+e) = weightMass d+weightMass e := by
  simp [weightMass, Pi.add_apply, Finset.sum_add_distrib]

theorem weightMass_point (x : V) : weightMass (pointWeight x) = 1 := by
  simp [weightMass, pointWeight]

theorem weightSum_add_left (d e f : V → ℝ) (R : V → V → ℝ) :
    weightSum (d+e) f R = weightSum d f R + weightSum e f R := by
  simp [weightSum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem weightSum_add_right (d e f : V → ℝ) (R : V → V → ℝ) :
    weightSum d (e+f) R = weightSum d e R + weightSum d f R := by
  simp [weightSum, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem weightSum_swap (d e : V → ℝ) (R : V → V → ℝ)
    (hR : ∀ i j, R i j = R j i) :
    weightSum d e R = weightSum e d R := by
  unfold weightSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hR j i]
  ring

theorem weightSum_point_left (x : V) (d : V → ℝ) (R : V → V → ℝ) :
    weightSum (pointWeight x) d R = fromPoint d R x := by
  unfold weightSum pointWeight fromPoint
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp

theorem weightSum_point_point (x y : V) (R : V → V → ℝ) :
    weightSum (pointWeight x) (pointWeight y) R = R x y := by
  rw [weightSum_point_left]
  simp [fromPoint, pointWeight, ite_mul]

theorem weightSum_const (d e : V → ℝ) (c : ℝ) :
    weightSum d e (fun _ _ ↦ c) = c * weightMass d * weightMass e := by
  unfold weightSum weightMass
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem weightSum_bounded {d e : V → ℝ} {R : V → V → ℝ} {c : ℝ}
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i) (hR : ∀ i j, R i j ≤ c) :
    weightSum d e R ≤ c*weightMass d*weightMass e := by
  rw [← weightSum_const]
  unfold weightSum
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (hR i j) (mul_nonneg (hd i) (he j))

theorem weightSum_diff_bounded {d : V → ℝ} {R R' : V → V → ℝ} {c : ℝ}
    (hd : ∀ i, 0 ≤ d i) (hR : ∀ i j, R i j - R' i j ≤ c) :
    weightedNumerator d R - weightedNumerator d R' ≤ c*weightMass d^2/2 := by
  have h := weightSum_bounded (d:=d) (e:=d) (R:=fun i j ↦ R i j - R' i j) hd hd hR
  simp only [weightSum, mul_sub, Finset.sum_sub_distrib] at h
  unfold weightedNumerator weightSum
  nlinarith only [h]

theorem fromPoint_point (x y : V) (R : V → V → ℝ) :
    fromPoint (pointWeight y) R x = R x y := by
  simp [fromPoint, pointWeight, ite_mul]

theorem numerator_add_edge {d : V → ℝ} {R : V → V → ℝ} (x y : V)
    (hs : ∀ i j, R i j = R j i) (hdiag : ∀ i, R i i = 0) :
    weightedNumerator (d+pointWeight x+pointWeight y) R =
       weightedNumerator d R + fromPoint d R x + fromPoint d R y + R x y := by
  unfold weightedNumerator
  simp only [weightSum_add_left, weightSum_add_right, weightSum_point_left, fromPoint_point, hdiag]
  rw [weightSum_swap d (pointWeight x) R hs, weightSum_swap d (pointWeight y) R hs]
  simp only [weightSum_point_left]
  linarith only [hs x y]

/-- Manuscript equation (3), conditional on its pointwise resistance comparison. -/
theorem add_edge_comparison {d : V → ℝ} {R R' : V → V → ℝ} (x y : V)
    (hM : 0 < weightMass d) (hd : ∀ i, 0 ≤ d i)
    (hs : ∀ i j, R i j = R j i) (hdiag : ∀ i, R i i = 0)
    (hloss : ∀ i j, R i j - R' i j ≤ (R x y)^2) :
    weightedK (d+pointWeight x+pointWeight y) R' - weightedK d R ≥
      (fromPoint d R x + fromPoint d R y + R x y - 2*weightedK d R) /
        (weightMass d+2) - (weightMass d+2)/2*(R x y)^2 := by
  let d' := d+pointWeight x+pointWeight y
  let M := weightMass d
  let K := weightedK d R
  let c := (R x y)^2
  have hMd' : weightMass d' = M+2 := by
    simp [d', M, weightMass_add, weightMass_point]
    ring
  have hd' : ∀ i, 0 ≤ d' i := by
    intro i
    dsimp [d', pointWeight]
    split <;> split <;> linarith [hd i]
  have hM' : 0 < M+2 := by dsimp [M]; linarith
  have hN := numerator_add_edge (d:=d) (R:=R) x y hs hdiag
  change weightedNumerator d' R = _ at hN
  have hl := weightSum_diff_bounded hd' hloss
  rw [hMd'] at hl
  have hMK : weightedNumerator d R = M*K := by
    dsimp [M,K,weightedK]
    field_simp [ne_of_gt hM]
  change weightedK d' R' - K ≥ _
  unfold weightedK at ⊢
  -- avoid unfolding K itself, preserving the normalization identity above
  rw [hMd']
  change weightedNumerator d' R'/(M+2) - K ≥
    (fromPoint d R x + fromPoint d R y + R x y - 2*K)/(M+2) - (M+2)/2*c
  rw [ge_iff_le]
  apply le_of_mul_le_mul_right _ hM'
  field_simp [ne_of_gt hM']
  rw [hMK] at hN
  nlinarith only [hl,hN]

/-- Manuscript equation (6): control the normalized objective after adding
degree mass, conditional on Rayleigh monotonicity on the old weighted pairs
and a uniform bound on the new resistance entries. -/
theorem added_mass_comparison {d δ : V → ℝ} {R₀ R : V → V → ℝ} {n : ℝ}
    (hM : 0 < weightMass d) (hδ : ∀ i, 0 ≤ δ i)
    (hd : ∀ i, 0 ≤ d i) (hK : 0 ≤ weightedK d R₀)
    (hR : ∀ i j, R i j ≤ n) (hn : 0 ≤ n)
    (hRay : ∀ i j, d i*d j*R i j ≤ d i*d j*R₀ i j) :
    weightedK (d+δ) R ≤ weightedK d R₀ + n*weightMass δ := by
  let M := weightMass d
  let Ξ := weightMass δ
  let K := weightedK d R₀
  have hΞ : 0 ≤ Ξ := Finset.sum_nonneg fun i hi ↦ hδ i
  have hM' : 0 < M+Ξ := by dsimp [M]; linarith
  have old : weightSum d d R ≤ weightSum d d R₀ := by
    unfold weightSum
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hRay i j
  have cross := weightSum_bounded hd hδ hR
  have cross' := weightSum_bounded hδ hd hR
  have new := weightSum_bounded hδ hδ hR
  have hMK : weightedNumerator d R₀ = M*K := by
    dsimp [M,K,weightedK]
    field_simp [ne_of_gt hM]
  have hnum : weightedNumerator (d+δ) R ≤ M*K+n*(M*Ξ+Ξ^2/2) := by
    unfold weightedNumerator
    simp only [weightSum_add_left, weightSum_add_right]
    unfold weightedNumerator at hMK
    change weightSum d d R₀ / 2 = M*K at hMK
    linarith only [old,cross,cross',new,hMK,
      show n * weightMass d * weightMass δ = n*M*Ξ by rfl,
      show n * weightMass δ * weightMass d = n*Ξ*M by rfl,
      show n * weightMass δ * weightMass δ = n*Ξ*Ξ by rfl]
  unfold weightedK
  rw [weightMass_add]
  change weightedNumerator (d+δ) R / (M+Ξ) ≤ K+n*Ξ
  apply (div_le_iff₀ hM').2
  have hK' : 0 ≤ K := hK
  have p := mul_nonneg hK' hΞ
  have q := mul_nonneg hn (sq_nonneg Ξ)
  nlinarith only [hnum,p,q]

#print axioms add_edge_comparison
#print axioms added_mass_comparison

end
end KiwiLean.S0007

````
