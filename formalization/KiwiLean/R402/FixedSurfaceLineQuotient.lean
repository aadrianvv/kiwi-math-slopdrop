module

public import KiwiLean.R402.FixedSurfaceLineTrace

@[expose] public section

/-!
# R402 §5: the actual binary line quotient and its trace

In the affine chart [1:t], a degree-b binary form P whose dehomogenization
has degree b gives an injective read of every homogeneous quotient grade into
K[t]/(p). At every grade at least b−1, monic remainders give its inverse.
If P annihilates the top apolar trace, this creates the compatible line
functional rather than taking its existence as an extra hypothesis.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceLineQuotient

open MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra
open R401.InverseSystemQuotient
open FixedSurfaceLineTrace FixedSurfaceLineBound
open scoped Polynomial

noncomputable section

variable {K : Type*} [Field K]

private theorem swappedCoordinate :
    (![Polynomial.X, 1] : Fin 2 → K[X]) ∘ swapVariables = ![1, Polynomial.X] := by
  funext i
  fin_cases i <;> rfl

private theorem swap_twice : swapVariables ∘ swapVariables = id := by
  funext i
  fin_cases i <;> rfl

theorem homogeneousLift_dehom {r : ℕ} (F : H (Fin 2) K r) :
    (homogeneousLift (dehom F.val) r).val = F.val := by
  have restored : (dehom F.val).homogenize r = rename swapVariables F.val :=
    Polynomial.homogenize_eq_of_isHomogeneous
      (show (rename swapVariables F.val).IsHomogeneous r from
        (show F.val.IsHomogeneous r from F.property).rename_isHomogeneous)
      (by rw [aeval_rename, swappedCoordinate]; rfl)
  change rename swapVariables ((dehom F.val).homogenize r) = F.val
  rw [restored, rename_rename, swap_twice, rename_id]
  rfl

theorem dehom_injective_grade (r : ℕ) :
    Function.Injective (fun F : H (Fin 2) K r => dehom F.val) := by
  intro F G eq
  change dehom F.val = dehom G.val at eq
  apply Subtype.ext
  rw [← homogeneousLift_dehom F, eq, homogeneousLift_dehom]

private theorem dehom_monomial (e : Fin 2 →₀ ℕ) (c : K) :
    dehom (monomial e c) = Polynomial.C c * Polynomial.X ^ (e 1) := by
  rw [dehom, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp

theorem dehom_degree_le_grade {r : ℕ} (F : H (Fin 2) K r) :
    (dehom F.val).natDegree ≤ r := by
  rw [F.val.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [dehom_monomial]
  have weight : e.weight 1 = r := F.property (MvPolynomial.mem_support_iff.mp he)
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_two] at weight
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at weight
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

abbrev principalGrade {b : ℕ} (P : H (Fin 2) K b) (r : ℕ) :
    Submodule K (H (Fin 2) K r) :=
  ((Ideal.span {P.val}).restrictScalars K).comap (H (Fin 2) K r).subtype

def lineRepresentative (p : K[X]) (r : ℕ) : H (Fin 2) K r →ₗ[K] AdjoinRoot p :=
  (lineRead p).toLinearMap.comp (H (Fin 2) K r).subtype

/-- The only degree-r forms becoming zero in the actual line quotient are the
multiples of the homogeneous binary equation P. Degree preservation is essential. -/
theorem lineRead_zero_iff {b r : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) (degree : p.natDegree = b) (nonzero : p ≠ 0)
    (F : H (Fin 2) K r) :
    lineRead p F.val = 0 ↔ F.val ∈ Ideal.span {P.val} := by
  rw [lineRead_apply, AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, hq⟩
    by_cases qzero : q = 0
    · have Fzero : F = 0 := (dehom_injective_grade r) (by simp [hq, qzero])
      simp [Fzero]
    have sumDegree : b + q.natDegree ≤ r := by
      have bound := dehom_degree_le_grade F
      rwa [hq, Polynomial.natDegree_mul nonzero qzero, degree] at bound
    let Q := homogeneousLift q (r - b)
    let product : H (Fin 2) K r := ⟨P.val * Q.val, by
      have g := (show P.val.IsHomogeneous b from P.property).mul Q.property
      rwa [Nat.add_sub_of_le (by omega : b ≤ r)] at g⟩
    have match' : F = product := (dehom_injective_grade r) (by
      change dehom F.val = dehom (P.val * Q.val)
      rw [map_mul, normalized, dehom_homogeneousLift q (r - b) (by omega), hq])
    exact ⟨Q.val, congrArg Subtype.val match'⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨dehom Q, by rw [hQ, map_mul, normalized]⟩

theorem lineRepresentative_ker {b : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) (degree : p.natDegree = b) (nonzero : p ≠ 0) (r : ℕ) :
    (lineRepresentative p r).ker = principalGrade P r := by
  ext F
  rw [LinearMap.mem_ker]
  exact lineRead_zero_iff P p normalized degree nonzero F

/-- The actual degree-r homogeneous quotient injects into the affine line ring. -/
def quotientRead {b : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) (degree : p.natDegree = b) (nonzero : p ≠ 0) (r : ℕ) :
    quotientPiece (Ideal.span {P.val}) r →ₗ[K] AdjoinRoot p :=
  (principalGrade P r).liftQ (lineRepresentative p r)
    (lineRepresentative_ker P p normalized degree nonzero r).ge

@[simp] theorem quotientRead_mk {b r : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) (degree : p.natDegree = b) (nonzero : p ≠ 0)
    (F : H (Fin 2) K r) :
    quotientRead P p normalized degree nonzero r ((principalGrade P r).mkQ F) =
      lineRead p F.val := rfl

theorem quotientRead_injective {b : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) (degree : p.natDegree = b) (nonzero : p ≠ 0) (r : ℕ) :
    Function.Injective (quotientRead P p normalized degree nonzero r) := by
  apply LinearMap.ker_eq_bot.mp
  rw [quotientRead, Submodule.ker_liftQ, lineRepresentative_ker P p normalized degree nonzero r,
    Submodule.mkQ_map_self]

/-- Bundle degree-r homogenization as a linear map, including truncation on
inputs of degree larger than r. The remainder input below never truncates. -/
def homogeneousLiftLinear (r : ℕ) : K[X] →ₗ[K] H (Fin 2) K r where
  toFun f := homogeneousLift f r
  map_add' f g := by
    apply Subtype.ext
    change rename _ ((f + g).homogenize r) = rename _ (f.homogenize r) + rename _ (g.homogenize r)
    rw [Polynomial.homogenize_add, map_add]
  map_smul' c f := by
    apply Subtype.ext
    change rename _ ((c • f).homogenize r) = c • rename _ (f.homogenize r)
    rw [Polynomial.homogenize_smul, map_smul]

private theorem remainder_fits {p : K[X]} (monic : p.Monic) (positive : 0 < p.natDegree)
    {r : ℕ} (enough : p.natDegree ≤ r + 1) (x : AdjoinRoot p) :
    (AdjoinRoot.modByMonicHom monic x).natDegree ≤ r := by
  have nonunit : p ≠ 1 := fun eq => by simp [eq] at positive
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk]
  have less := Polynomial.natDegree_modByMonic_lt g monic nonunit
  omega

theorem lineRead_remainder {p : K[X]} (monic : p.Monic) (positive : 0 < p.natDegree)
    {r : ℕ} (enough : p.natDegree ≤ r + 1) (x : AdjoinRoot p) :
    lineRead p (homogeneousLift (AdjoinRoot.modByMonicHom monic x) r).val = x := by
  rw [lineRead_apply, dehom_homogeneousLift _ _ (remainder_fits monic positive enough x)]
  exact AdjoinRoot.mk_leftInverse monic x

theorem quotientRead_surjective {b : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) (degree : p.natDegree = b) (monic : p.Monic)
    (positive : 0 < p.natDegree) {r : ℕ} (enough : p.natDegree ≤ r + 1) :
    Function.Surjective (quotientRead P p normalized degree monic.ne_zero r) := by
  intro x
  refine ⟨(principalGrade P r).mkQ (homogeneousLift (AdjoinRoot.modByMonicHom monic x) r), ?_⟩
  rw [quotientRead_mk, lineRead_remainder monic positive enough]

/-- The actual line functional, obtained by reading the top-degree lift of a
monic remainder. -/
def remainderTrace {k : ℕ} {p : K[X]} (monic : p.Monic) (G : H (Fin 2) K k →ₗ[K] K) :
    AdjoinRoot p →ₗ[K] K :=
  G.comp ((homogeneousLiftLinear k).comp (AdjoinRoot.modByMonicHom monic))

theorem remainderTrace_compatible {b k : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) (degree : p.natDegree = b) (monic : p.Monic)
    (positive : 0 < p.natDegree) (enough : p.natDegree ≤ k + 1)
    (G : H (Fin 2) K k →ₗ[K] K) (annihilates : P.val ∈ apolarIdeal G) :
    CompatibleLineTrace p G (remainderTrace monic G) := by
  intro F
  let lift := homogeneousLift (AdjoinRoot.modByMonicHom monic (lineRead p F.val)) k
  have difference_zero : lineRead p (lift - F : H (Fin 2) K k).val = 0 := by
    change lineRead p (lift.val - F.val) = 0
    rw [map_sub, lineRead_remainder monic positive enough, sub_self]
  have difference_principal :=
    (lineRead_zero_iff P p normalized degree monic.ne_zero (lift - F)).mp difference_zero
  have principal_apolar : Ideal.span {P.val} ≤ apolarIdeal G :=
    Ideal.span_le.mpr (by simpa using annihilates)
  have difference_apolar := principal_apolar difference_principal
  have kills : lift - F ∈ G.ker := by
    rw [top_ker]
    exact difference_apolar
  have eq := LinearMap.mem_ker.mp kills
  change G lift = G F
  rwa [map_sub, sub_eq_zero] at eq

/-- The actual binary apolar minimum now supplies both the line functional and
the no-nonzero-ideal condition required in Eq.(11). -/
theorem remainderTrace_idealFree {b k : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) (degree : p.natDegree = b) (monic : p.Monic)
    (positive : 0 < p.natDegree) (enough : p.natDegree ≤ k + 1)
    (G : H (Fin 2) K k →ₗ[K] K) (annihilates : P.val ∈ apolarIdeal G)
    (minimum : ∀ {d : ℕ} (F : H (Fin 2) K d), d < b →
      F.val ∈ apolarIdeal G → F.val = 0) :
    IdealFree (remainderTrace monic G).ker :=
  lineTrace_idealFree_of_apolar_min p monic positive enough G (remainderTrace monic G)
    (remainderTrace_compatible P p normalized degree monic positive enough G annihilates)
    (fun F smaller hF => minimum F (by simpa only [degree] using smaller) hF)

end

end KiwiLean.R402.FixedSurfaceLineQuotient
