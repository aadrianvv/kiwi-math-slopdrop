import KiwiLean.R402.FixedSurfaceRankBudget
import KiwiLean.R402.FixedSurfaceChartCutBound
import KiwiLean.R402.FixedSurfaceCoordinateFlags

/-!
# R402 §5: the coordinate-flag image bound feeds the actual rank budget

The two literal coordinate cuts, their affine directions, and the map
from the degree quotient to the ambient quotient are constructed here.
The bound is on the same `imageIdeal` used by the actual Eq.(12) budget,
not a second image dimension with no comparison. The mathematical
inputs still include the fixed equation, binary apolar minimality and
the actual maximality at the chosen flag.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceCoordinateBudget

open MvPolynomial
open R401.ApolarTrace R401.InverseSystemQuotient
open HyperplaneSequence FixedSurfacePrincipalSequence FixedSurfaceRankBudget
open FixedSurfaceCutRanks FixedSurfaceCutMotion FixedSurfaceLineTrace
open FixedSurfaceChartCutBound FixedSurfaceHypersurfaceCut FixedSurfaceCoordinateFlags
open scoped Polynomial

noncomputable section

variable {K σ : Type*} [Field K]

/-- Degree-r representatives read in the whole principal quotient ring. -/
def toHypersurfaceRepresentative {b : ℕ} (P : H σ K b) (r : ℕ) :
    H σ K r →ₗ[K] RingOf P :=
  (hypersurfaceMk P).toLinearMap.domRestrict _

theorem toHypersurfaceRepresentative_ker {b : ℕ} (P : H σ K b) (r : ℕ) :
    (toHypersurfaceRepresentative P r).ker = idealDegree (principal P) r := by
  ext F
  rw [LinearMap.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The genuine image of a homogeneous ideal grade in the ambient quotient. -/
def hypersurfaceIdealImage {b : ℕ} (P : H σ K b) (J : Ideal (MvPolynomial σ K)) (r : ℕ) :
    Submodule K (RingOf P) :=
  (idealDegree J r).map (toHypersurfaceRepresentative P r)

def degreeQuotientRead {b : ℕ} (P : H σ K b) (r : ℕ) :
    quotientPiece (principal P) r →ₗ[K] RingOf P :=
  (idealDegree (principal P) r).liftQ (toHypersurfaceRepresentative P r)
    (toHypersurfaceRepresentative_ker P r).ge

theorem degreeQuotientRead_injective {b : ℕ} (P : H σ K b) (r : ℕ) :
    Function.Injective (degreeQuotientRead P r) := by
  apply LinearMap.ker_eq_bot.mp
  rw [degreeQuotientRead, Submodule.ker_liftQ, toHypersurfaceRepresentative_ker, Submodule.mkQ_map_self]

theorem hypersurfaceIdealImage_rank {b : ℕ} (P : H σ K b) (J : Ideal (MvPolynomial σ K)) (r : ℕ) :
    Module.finrank K (hypersurfaceIdealImage P J r) =
      Module.finrank K (imageIdeal (principal P) J r) := by
  have mapImage : (imageIdeal (principal P) J r).map (degreeQuotientRead P r) =
      hypersurfaceIdealImage P J r := by
    rw [imageIdeal, ← Submodule.map_comp]
    rfl
  rw [← mapImage, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj
    ((degreeQuotientRead_injective P r).comp (Submodule.injective_subtype _))

theorem hypersurfaceIdealImage_graded {b : ℕ} (P : H σ K b) (J : Ideal (MvPolynomial σ K)) (r : ℕ) :
    hypersurfaceIdealImage P J r ≤ hypersurfaceGrade P r := by
  rintro _ ⟨F, _, rfl⟩
  rw [hypersurfaceGrade_nonnegative P r (by omega)]
  exact ⟨F.val, F.property, rfl⟩

section Actual

/-- The surviving binary variable, viewed in the first, respectively second, cut input. -/
def outerDirection {b : ℕ} (P : H FlagVariables K b) (c : Fin 2) : RingOf P :=
  hypersurfaceMk P (MvPolynomial.X (some (some c)))

def innerDirection {b : ℕ} (P : H FlagVariables K b) (c : Fin 2) : CutAlgebra (coordinateElement P) :=
  toCoordinateCut P (MvPolynomial.X (some (some c)))

theorem outerDirection_degree {b : ℕ} (P : H FlagVariables K b)
    (binaryNonzero : (binaryEquation P).val ≠ 0) (c : Fin 2) (d : ℤ) (v : RingOf P)
    (vIn : v ∈ (chartFirstCut P binaryNonzero).grade d) :
    outerDirection P c * v ∈ (chartFirstCut P binaryNonzero).grade (d + 1) :=
  linear_mul_hypersurfaceGrade P ⟨_, isHomogeneous_X K (some (some c))⟩ d v vIn

theorem innerDirection_degree {b : ℕ} (P : H FlagVariables K b)
    (binaryNonzero : (binaryEquation P).val ≠ 0) (c : Fin 2) (d : ℤ)
    (v : CutAlgebra (coordinateElement P)) (vIn : v ∈ (chartSecondCut P binaryNonzero).grade d) :
    innerDirection P c * v ∈ (chartSecondCut P binaryNonzero).grade (d + 1) := by
  rw [chartSecondGrade] at vIn ⊢
  change coordinateEquiv P (innerDirection P c * v) ∈ hypersurfaceGrade (restrictEquation P) (d + 1)
  rw [map_mul, innerDirection, coordinateEquiv_mk, dropCoordinate_some]
  exact linear_mul_hypersurfaceGrade (restrictEquation P) ⟨_, isHomogeneous_X K (some c)⟩ d
    (coordinateEquiv P v) vIn

theorem line_read_direction {b : ℕ} (P : H FlagVariables K b) (p : K[X])
    (normalized : dehom (binaryEquation P).val = p) (c : Fin 2) :
    binaryAffineRead (binaryEquation P) p normalized (binaryChart P
      (cutMk (K := K) (secondCoordinate P) (innerDirection P c))) =
      (![1, AdjoinRoot.root p] : Fin 2 → AdjoinRoot p) c := by
  change binaryAffineRead (binaryEquation P) p normalized (binaryChart P
    ((Ideal.Quotient.mkₐ K (Ideal.span {secondCoordinate P}))
      (toCoordinateCut P (MvPolynomial.X (some (some c)))))) = _
  rw [binaryChart_mk_mk, dropCoordinate_some, dropCoordinate_some]
  change binaryAffineRead (binaryEquation P) p normalized (binaryMk (binaryEquation P) (MvPolynomial.X c)) = _
  rw [binaryAffineRead_mk]
  fin_cases c <;> simp [lineRead, dehom]

/-- Eq. (11) for the actual `imageIdeal` in the graded principal quotient
used by the closing contradiction. The chosen flag is genuinely the two
coordinate cuts; only its apolar and maximum-rank hypotheses remain. -/
theorem coordinate_imageIdeal_bound [CharZero K] {b k l : ℕ} (P : H FlagVariables K b)
    (binaryNonzero : (binaryEquation P).val ≠ 0) (p : K[X])
    (normalized : dehom (binaryEquation P).val = p) (degree : p.natDegree = b)
    (monic : p.Monic) (positive : 0 < p.natDegree) (enough : p.natDegree ≤ k + 1) (within : l ≤ k)
    (J : Ideal (MvPolynomial FlagVariables K)) (G : H (Fin 2) K k →ₗ[K] K)
    (annihilates : (binaryEquation P).val ∈ apolarIdeal G)
    (minimum : ∀ {d : ℕ} (F : H (Fin 2) K d), d < b → F.val ∈ apolarIdeal G → F.val = 0)
    (restriction : ∀ F : H FlagVariables K l, F.val ∈ J → (binaryEquation F).val ∈ apolarIdeal G)
    (outerMax : ∀ j < l, ∀ c s, Module.finrank K
      (cutFamily (chartFirstCut P binaryNonzero) (hypersurfaceIdealImage P J l)
        l (j + 1) (outerDirection P c) s).range ≤ Module.finrank K
      (cutFamily (chartFirstCut P binaryNonzero) (hypersurfaceIdealImage P J l)
        l (j + 1) (outerDirection P c) 0).range)
    (innerMax : ∀ j ≤ l, ∀ i < l - j, ∀ c s, Module.finrank K
      (cutFamily (chartSecondCut P binaryNonzero)
        (cutImage (chartFirstCut P binaryNonzero) (hypersurfaceIdealImage P J l) l j)
        (l - j) (i + 1) (innerDirection P c) s).range ≤ Module.finrank K
      (cutFamily (chartSecondCut P binaryNonzero)
        (cutImage (chartFirstCut P binaryNonzero) (hypersurfaceIdealImage P J l) l j)
        (l - j) (i + 1) (innerDirection P c) 0).range) :
    Module.finrank K (imageIdeal (principal P) J l) ≤ (b + 1).choose 3 := by
  rw [← hypersurfaceIdealImage_rank, congrArg (fun n : ℕ => (n + 1).choose 3) degree.symm]
  refine fixedSurface_image_rank_bound (chartFirstCut P binaryNonzero) (chartSecondCut P binaryNonzero)
    (hypersurfaceIdealImage P J l) l k b within (hypersurfaceIdealImage_graded P J l)
    (chart_first_grades P binaryNonzero _ l) (binaryEquation P) p normalized degree monic positive
    enough G annihilates minimum (binaryChart P) ?_ ?_ (outerDirection P) (innerDirection P)
    (outerDirection_degree P binaryNonzero) (innerDirection_degree P binaryNonzero)
    (line_read_direction P p normalized 0) (line_read_direction P p normalized 1)
    (line_read_direction P p normalized 0) (line_read_direction P p normalized 1) outerMax innerMax
  · intro d v vIn
    have transfer := binaryChart_preserves_second_grade P binaryNonzero d v vIn
    by_cases neg : d < 0
    · rw [hypersurfaceGrade_negative _ _ neg] at transfer
      have zero : binaryChart P (cutMk (K := K) (secondCoordinate P) v) = 0 :=
        (Submodule.mem_bot K).mp transfer
      rw [zero]
      exact Submodule.zero_mem _
    · rw [hypersurfaceGrade_nonnegative _ _ (Int.not_lt.mp neg)] at transfer
      exact transfer
  · rintro _ ⟨F, hF, rfl⟩
    refine ⟨binaryEquation F, restriction F hF, ?_⟩
    exact (binaryChart_mk_mk P F.val).symm

end Actual

end

end KiwiLean.R402.FixedSurfaceCoordinateBudget
