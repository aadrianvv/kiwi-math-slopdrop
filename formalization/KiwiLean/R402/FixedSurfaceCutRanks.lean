module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# R402 §5: the actual homogeneous cut filtration

For T in degree l, T_j consists of the degree-l−j elements whose H^j
multiple lies in T. Restriction modulo H has kernel exactly H T_{j+1}.
Regularity gives injectivity, so rank-nullity telescopes.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KiwiLean.R402.FixedSurfaceCutRanks

noncomputable section

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- The graded multiplication and division facts for a regular degree-one cut. Negative
pieces are zero. No generality or derivative-of-cut condition is assumed here. -/
structure HomogeneousCut (x : B) where
  grade : ℤ → Submodule K B
  finite : ∀ d, Module.Finite K (grade d)
  negative : ∀ d < 0, grade d = ⊥
  injective : Function.Injective (fun v : B => x * v)
  mul_grade : ∀ d v, v ∈ grade d → x * v ∈ grade (d + 1)
  divide_grade : ∀ d v, v ∈ grade d → x ∣ v → ∃ w ∈ grade (d - 1), v = x * w

abbrev CutAlgebra (x : B) := B ⧸ Ideal.span ({x} : Set B)

def mulLinear (x : B) : B →ₗ[K] B where
  toFun v := x * v
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

/-- The manuscript's graded preimage T_j. -/
def cutSubspace {x : B} (data : HomogeneousCut (K := K) x) (T : Submodule K B) (l j : ℕ) :
    Submodule K B :=
  data.grade ((l : ℤ) - j) ⊓ T.comap (mulLinear (x ^ j))

private theorem cutSubspace_finite {x : B} (data : HomogeneousCut (K := K) x)
    (T : Submodule K B) (l j : ℕ) : Module.Finite K (cutSubspace data T l j) := by
  let _ := data.finite ((l : ℤ) - j)
  exact Module.Finite.of_injective
    (Submodule.inclusion (inf_le_left : cutSubspace data T l j ≤ data.grade ((l : ℤ) - j)))
    (Submodule.inclusion_injective inf_le_left)

def restrictCut {x : B} (data : HomogeneousCut (K := K) x) (T : Submodule K B) (l j : ℕ) :
    cutSubspace data T l j →ₗ[K] CutAlgebra x :=
  (Ideal.Quotient.mkₐ K (Ideal.span ({x} : Set B))).toLinearMap.domRestrict _

/-- The manuscript's U_j as the actual quotient image, not an abstract dimension. -/
def cutImage {x : B} (data : HomogeneousCut (K := K) x) (T : Submodule K B) (l j : ℕ) :
    Submodule K (CutAlgebra x) :=
  (restrictCut data T l j).range

theorem cutImage_finite {x : B} (data : HomogeneousCut (K := K) x)
    (T : Submodule K B) (l j : ℕ) : Module.Finite K (cutImage data T l j) := by
  let _ := cutSubspace_finite data T l j
  exact Module.Finite.range _

/-- Multiplication by H sends T_{j+1} into T_j. -/
def liftCut {x : B} (data : HomogeneousCut (K := K) x) (T : Submodule K B) (l j : ℕ) :
    cutSubspace data T l (j + 1) →ₗ[K] cutSubspace data T l j :=
  LinearMap.codRestrict _ ((mulLinear x).domRestrict _) (fun v => by
    change x * (v : B) ∈ data.grade ((l : ℤ) - j) ∧ x ^ j * (x * (v : B)) ∈ T
    have grad : (l : ℤ) - (j + 1 : ℕ) + 1 = (l : ℤ) - j := by omega
    refine ⟨grad ▸ data.mul_grade _ _ v.property.1, ?_⟩
    rw [← mul_assoc, ← pow_succ]
    exact v.property.2)

theorem liftCut_injective {x : B} (data : HomogeneousCut (K := K) x) (T : Submodule K B)
    (l j : ℕ) : Function.Injective (liftCut data T l j) := by
  intro v w eq
  apply Subtype.ext
  exact data.injective (congrArg Subtype.val eq)

/-- The kernel identification behind the two-cut argument. The reverse inclusion uses
homogeneous division, not division by a unit. -/
theorem range_liftCut_eq_ker_restrictCut {x : B} (data : HomogeneousCut (K := K) x)
    (T : Submodule K B) (l j : ℕ) : (liftCut data T l j).range = (restrictCut data T l j).ker := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  change (∃ w : cutSubspace data T l (j + 1), liftCut data T l j w = v) ↔
    Ideal.Quotient.mk (Ideal.span ({x} : Set B)) (v : B) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, equality⟩
    exact ⟨w.val, (congrArg Subtype.val equality).symm⟩
  · intro dvd
    obtain ⟨w, wGrade, eq⟩ := data.divide_grade ((l : ℤ) - j) (v : B) v.property.1 dvd
    have g : (l : ℤ) - (j : ℤ) - 1 = (l : ℤ) - (j + 1 : ℕ) := by omega
    have wIn : x ^ (j + 1) * w ∈ T := by
      rw [pow_succ, mul_assoc, ← eq]
      exact v.property.2
    exact ⟨⟨w, ⟨g ▸ wGrade, wIn⟩⟩, Subtype.ext eq.symm⟩

theorem cut_rank_step {x : B} (data : HomogeneousCut (K := K) x) (T : Submodule K B) (l j : ℕ) :
    Module.finrank K (cutImage data T l j) + Module.finrank K (cutSubspace data T l (j + 1)) =
      Module.finrank K (cutSubspace data T l j) := by
  let _ := cutSubspace_finite data T l j
  have rank := (restrictCut data T l j).finrank_range_add_finrank_ker
  rw [← range_liftCut_eq_ker_restrictCut data T l j,
    LinearMap.finrank_range_of_inj (liftCut_injective data T l j)] at rank
  exact rank

private theorem telescope (u v : ℕ → ℕ) (step : ∀ j, u j + v (j + 1) = v j) (N : ℕ) :
    (∑ j ∈ range N, u j) + v N = v 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, add_assoc, step, ih]

/-- Exact dimension decomposition into all quotient images, with terminal T_{l+1}=0
and initial T₀=T accounted for. -/
theorem cut_rank_decomposition {x : B} (data : HomogeneousCut (K := K) x) (T : Submodule K B)
    (l : ℕ) (graded : T ≤ data.grade l) :
    Module.finrank K T = ∑ j ∈ range (l + 1), Module.finrank K (cutImage data T l j) := by
  have first : cutSubspace data T l 0 = T := by
    ext v
    change (v ∈ data.grade ((l : ℤ) - (0 : ℕ)) ∧ x ^ 0 * v ∈ T) ↔ v ∈ T
    rw [Nat.cast_zero, sub_zero, pow_zero, one_mul]
    exact and_iff_right_of_imp (fun h => graded h)
  have last : cutSubspace data T l (l + 1) = ⊥ := by
    apply bot_unique
    have neg : (l : ℤ) - (l + 1 : ℕ) < 0 := by omega
    exact fun v hv => (data.negative _ neg) ▸ hv.1
  have total := telescope (fun j => Module.finrank K (cutImage data T l j))
    (fun j => Module.finrank K (cutSubspace data T l j)) (cut_rank_step data T l) (l + 1)
  rw [last, finrank_bot, add_zero, first] at total
  exact total.symm

end

end KiwiLean.R402.FixedSurfaceCutRanks
