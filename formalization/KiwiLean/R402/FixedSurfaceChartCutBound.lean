module

public import KiwiLean.R402.FixedSurfaceLineQuotient
public import KiwiLean.R402.FixedSurfaceCutMotion

@[expose] public section

/-!
# R402 §5: Eq. (11) from an explicit regular chart flag

For the actual two cuts, identify the line ring with the homogeneous
binary quotient by P. Its affine read is injective on each grade, and the
minimal apolar relation constructs an ideal-free compatible trace there.
The maximal-rank variation of the two cut directions supplies the 1,t
multiplications. Thus Eq. (11) follows without postulating an affine
read, ideal-free kernel, or product inclusions.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceChartCutBound

open MvPolynomial
open R401.ApolarTrace
open FixedSurfaceCutRanks FixedSurfaceLineTrace FixedSurfaceLineQuotient
open FixedSurfaceLineBound FixedSurfaceCutMotion
open scoped Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The homogeneous ring attached to the actual binary equation. -/
abbrev BinaryQuotient {b : ℕ} (P : H (Fin 2) K b) :=
  MvPolynomial (Fin 2) K ⧸ Ideal.span {P.val}

def binaryMk {b : ℕ} (P : H (Fin 2) K b) : MvPolynomial (Fin 2) K →ₐ[K] BinaryQuotient P :=
  Ideal.Quotient.mkₐ K (Ideal.span {P.val})

def binaryGrade {b : ℕ} (P : H (Fin 2) K b) (r : ℕ) : Submodule K (BinaryQuotient P) :=
  (H (Fin 2) K r).map (binaryMk P).toLinearMap

/-- The affine read of the whole homogeneous quotient ring. Only restrictions
to an individual homogeneous grade, not this entire map, are injective. -/
def binaryAffineRead {b : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) : BinaryQuotient P →ₐ[K] AdjoinRoot p :=
  Ideal.Quotient.liftₐ _ (lineRead p) (fun Y hY => by
    rw [lineRead_apply, AdjoinRoot.mk_eq_zero]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hY
    exact ⟨dehom q, by rw [hq, map_mul, normalized]⟩)

@[simp] theorem binaryAffineRead_mk {b : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) (F : MvPolynomial (Fin 2) K) :
    binaryAffineRead P p normalized (binaryMk P F) = lineRead p F := rfl

theorem binaryAffineRead_injOn {b : ℕ} (P : H (Fin 2) K b) (p : K[X])
    (normalized : dehom P.val = p) (degree : p.natDegree = b) (nonzero : p ≠ 0) (r : ℕ) :
    Set.InjOn (binaryAffineRead P p normalized) (binaryGrade P r) := by
  rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ eq
  change binaryAffineRead P p normalized (binaryMk P F) =
    binaryAffineRead P p normalized (binaryMk P G) at eq
  have dead : lineRead p (F - G) = 0 := by
    rw [map_sub, ← binaryAffineRead_mk P p normalized, ← binaryAffineRead_mk P p normalized,
      eq, sub_self]
  let diff : H (Fin 2) K r := ⟨F - G, (H (Fin 2) K r).sub_mem hF hG⟩
  have belongs : F - G ∈ Ideal.span {P.val} :=
    (lineRead_zero_iff P p normalized degree nonzero diff).mp dead
  have deadQuot : binaryMk P (F - G) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr belongs
  rwa [map_sub, sub_eq_zero] at deadQuot

variable {B : Type*} [CommRing B] [Algebra K B]

/-- The actual quotient map by one chosen regular cut. -/
def cutMk (x : B) : B →ₐ[K] CutAlgebra x := Ideal.Quotient.mkₐ K (Ideal.span ({x} : Set B))

theorem cutImage_zero_eq_map {x : B} (data : HomogeneousCut (K := K) x)
    (T : Submodule K B) (l : ℕ) (graded : T ≤ data.grade l) :
    cutImage data T l 0 = T.map (cutMk (K := K) x).toLinearMap := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v.val, ?_, rfl⟩
    simpa [mulLinear] using v.property.2
  · rintro ⟨v, vIn, rfl⟩
    refine ⟨⟨v, ?_⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa using graded vIn
    · simpa [mulLinear] using vIn

theorem read_mem_binaryGrade {b : ℕ} {x : B} (data : HomogeneousCut (K := K) x)
    (T : Submodule K B) (l i : ℕ) (P : H (Fin 2) K b)
    (chart : CutAlgebra x ≃ₐ[K] BinaryQuotient P)
    (graded : ∀ d v, v ∈ data.grade d →
      chart (cutMk (K := K) x v) ∈ binaryGrade P d.toNat)
    (v : cutImage data T l i) :
    chart v.val ∈ binaryGrade P ((l : ℤ) - i).toNat := by
  obtain ⟨u, hu⟩ := v.property
  rw [← hu]
  exact graded _ _ u.property.1

/-- The exact Eq. (11) bound under the actual geometric contents of a flag:
regular graded cuts, a graded binary identification, two degree-one coordinate
directions on each ring, their maximal-rank conditions, and specialization of
the original apolar subspace on the line. -/
theorem fixedSurface_image_rank_bound [CharZero K] {x : B}
    (first : HomogeneousCut (K := K) x) {y : CutAlgebra x}
    (second : HomogeneousCut (K := K) y)
    (T : Submodule K B) (l k b : ℕ) (within : l ≤ k) (gradedFirst : T ≤ first.grade l)
    (gradedSecond : ∀ j ≤ l, cutImage first T l j ≤ second.grade (l - j : ℕ))
    (P : H (Fin 2) K b) (p : K[X]) (normalized : dehom P.val = p)
    (degree : p.natDegree = b) (monic : p.Monic) (positive : 0 < p.natDegree)
    (enough : p.natDegree ≤ k + 1) (G : H (Fin 2) K k →ₗ[K] K)
    (annihilates : P.val ∈ apolarIdeal G)
    (minimum : ∀ {d : ℕ} (F : H (Fin 2) K d), d < b → F.val ∈ apolarIdeal G → F.val = 0)
    (chart : CutAlgebra y ≃ₐ[K] BinaryQuotient P)
    (gradedChart : ∀ d v, v ∈ second.grade d → chart (cutMk (K := K) y v) ∈ binaryGrade P d.toNat)
    (apolarRestriction : ∀ v ∈ T, ∃ F : H (Fin 2) K l, F.val ∈ apolarIdeal G ∧
       binaryMk P F.val = chart (cutMk (K := K) y (cutMk (K := K) x v)))
    (outerDirections : Fin 2 → B) (innerDirections : Fin 2 → CutAlgebra x)
    (outerDegree : ∀ c d v, v ∈ first.grade d → outerDirections c * v ∈ first.grade (d + 1))
    (innerDegree : ∀ c d v, v ∈ second.grade d → innerDirections c * v ∈ second.grade (d + 1))
    (outerOne : binaryAffineRead P p normalized (chart (cutMk (K := K) y (cutMk (K := K) x (outerDirections 0)))) = 1)
    (outerT : binaryAffineRead P p normalized (chart (cutMk (K := K) y (cutMk (K := K) x (outerDirections 1)))) =
      AdjoinRoot.root p)
    (innerOne : binaryAffineRead P p normalized (chart (cutMk (K := K) y (innerDirections 0))) = 1)
    (innerT : binaryAffineRead P p normalized (chart (cutMk (K := K) y (innerDirections 1))) = AdjoinRoot.root p)
    (outerMax : ∀ j < l, ∀ c s,
      Module.finrank K (cutFamily first T l (j + 1) (outerDirections c) s).range ≤
      Module.finrank K (cutFamily first T l (j + 1) (outerDirections c) 0).range)
    (innerMax : ∀ j ≤ l, ∀ i < l - j, ∀ c s,
      Module.finrank K (cutFamily second (cutImage first T l j) (l - j) (i + 1)
        (innerDirections c) s).range ≤
      Module.finrank K (cutFamily second (cutImage first T l j) (l - j) (i + 1)
        (innerDirections c) 0).range) :
    Module.finrank K T ≤ (p.natDegree + 1).choose 3 := by
  let ρ : CutAlgebra y →ₐ[K] AdjoinRoot p :=
    (binaryAffineRead P p normalized).comp chart.toAlgHom
  let ρouter : CutAlgebra x →ₐ[K] AdjoinRoot p := ρ.comp (cutMk (K := K) y)
  let read (j i : ℕ) :
      cutImage second (cutImage first T l j) (l - j) i →ₗ[K] AdjoinRoot p :=
    ρ.toLinearMap.domRestrict _
  have injective (j i : ℕ) : Function.Injective (read j i) := by
    intro u v eq
    apply Subtype.ext
    apply chart.injective
    apply binaryAffineRead_injOn P p normalized degree monic.ne_zero ((l - j : ℕ) - (i : ℤ)).toNat
    · exact read_mem_binaryGrade second (cutImage first T l j) (l - j) i P chart gradedChart u
    · exact read_mem_binaryGrade second (cutImage first T l j) (l - j) i P chart gradedChart v
    · exact eq
  have mapRead (j i : ℕ) :
      (read j i).range = (cutImage second (cutImage first T l j) (l - j) i).map ρ.toLinearMap :=
    LinearMap.range_domRestrict _ _
  have firstRead (j : ℕ) (hj : j ≤ l) :
      (read j 0).range = (cutImage first T l j).map ρouter.toLinearMap := by
    rw [mapRead, cutImage_zero_eq_map second _ _ (gradedSecond j hj)]
    exact (Submodule.map_comp _ _ _).symm
  have idealFreeTrace : IdealFree (remainderTrace monic G).ker :=
    remainderTrace_idealFree P p normalized degree monic positive enough G annihilates minimum
  have baseIn : (read 0 0).range ≤ (remainderTrace monic G).ker := by
    rw [firstRead 0 (Nat.zero_le l), cutImage_zero_eq_map first T l gradedFirst]
    rintro _ ⟨a, ⟨v, vIn, rfl⟩, rfl⟩
    obtain ⟨F, FAp, eq⟩ := apolarRestriction v vIn
    change binaryAffineRead P p normalized (chart (cutMk (K := K) y (cutMk (K := K) x v))) ∈
      (remainderTrace monic G).ker
    rw [← eq, binaryAffineRead_mk]
    exact lineRead_mem_ker_of_apolar p G (remainderTrace monic G)
      (remainderTrace_compatible P p normalized degree monic positive enough G annihilates)
      within F FAp
  refine two_actual_cuts_bound first second T l gradedFirst gradedSecond p monic positive read
    injective (fun I hI => idealFreeTrace I (hI.trans baseIn)) ?_ ?_
  · intro j hj
    rw [firstRead (j + 1) (by omega), firstRead j (by omega)]
    exact readCutImage_expands_of_maximal first T l j ρouter (outerDirections 0) (outerDirections 1)
      (AdjoinRoot.root p) (outerDegree 0) (outerDegree 1) outerOne outerT
      (outerMax j hj 0) (outerMax j hj 1)
  · intro j hj i hi
    rw [mapRead, mapRead]
    exact readCutImage_expands_of_maximal second (cutImage first T l j) (l - j) i ρ
      (innerDirections 0) (innerDirections 1) (AdjoinRoot.root p) (innerDegree 0) (innerDegree 1)
      innerOne innerT (innerMax j hj i hi 0) (innerMax j hj i hi 1)

end

end KiwiLean.R402.FixedSurfaceChartCutBound
