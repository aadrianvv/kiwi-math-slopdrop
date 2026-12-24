module

public import KiwiLean.R402.FixedFlagCoordinates

@[expose] public section

/-!
# R402 §5: maxima of the actual filtered multiplication maps on the flag

The selected cuts are not assumed to have maximal rank. In the affine
plane parameters use the true graded multiplication maps H^j modulo
T. After fixing the plane, use the true projected subspaces U_j and
the graded maps for the second cut. These are polynomial on the
actual affine parameter lines, so the earlier two-stage guard lemma
selects simultaneous maxima without sacrificing the original graph open.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedFlagRankPlacement

open MvPolynomial Finset
open FixedFlagAvoidance FixedFlagCoordinates FixedSurfaceGenericRanks
open FixedSurfaceHypersurfaceCut FixedSurfaceCutRanks FixedSurfaceCutMotion
open GrassmannianSquareZero R401.ApolarTrace

noncomputable section

variable {K : Type*} [Field K]

/-- The linear part of the actual affine first cut gauge. -/
def planeVariation : PlaneParameters K →ₗ[K] MvPolynomial AmbientVars K where
  toFun a := -(a 0 • X (Sum.inl 0)) - a 1 • X (Sum.inl 1) - a 2 • X (Sum.inr 0)
  map_add' a b := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c a := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_neg, smul_sub,
    RingHom.id_apply]

/-- The linear part of the actual affine second cut gauge. -/
def lineVariation : LineParameters K →ₗ[K] MvPolynomial AmbientVars K where
  toFun z := -(z 0 • X (Sum.inl 0)) - z 1 • X (Sum.inl 1)
  map_add' a b := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c a := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_neg, smul_sub,
    RingHom.id_apply]

theorem planeForm_affine (a : PlaneParameters K) :
    planeForm a = X (Sum.inr 1) + planeVariation a := by
  change _ = (X (Sum.inr 1) : MvPolynomial AmbientVars K) + (-(a 0 • X (Sum.inl 0)) - a 1 • X (Sum.inl 1) - a 2 • X (Sum.inr 0))
  simp only [planeForm, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  abel

theorem lineForm_affine (z : LineParameters K) :
    lineForm z = X (Sum.inr 0) + lineVariation z := by
  change _ = (X (Sum.inr 0) : MvPolynomial AmbientVars K) + (-(z 0 • X (Sum.inl 0)) - z 1 • X (Sum.inl 1))
  simp only [lineForm, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  abel

/-- Actual ambient image of the first and second cut forms. -/
def firstElement {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) : RingOf P :=
  hypersurfaceMk P (planeForm a)

def planeMk {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) :
    RingOf P →ₐ[K] CutAlgebra (firstElement P a) :=
  Ideal.Quotient.mkₐ K (Ideal.span {firstElement P a})

def secondElement {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K) :
    CutAlgebra (firstElement P a) :=
  planeMk P a (hypersurfaceMk P (lineForm z))

/-- The plane grade is defined as the actual projection of the ambient
homogeneous grade, even before choosing any regularity proof. -/
def planeGrade {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (d : ℤ) :
    Submodule K (CutAlgebra (firstElement P a)) :=
  (hypersurfaceGrade P d).map (planeMk P a).toLinearMap

/-- The true U_j in the plane, still meaningful at every candidate plane. -/
def preselectedCutImage {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (T : Submodule K (RingOf P)) (l j : ℕ) : Submodule K (CutAlgebra (firstElement P a)) :=
  (hypersurfaceGrade P ((l : ℤ) - j) ⊓
    T.comap (mulLinear (firstElement P a ^ j))).map (planeMk P a).toLinearMap

theorem preselectedCutImage_eq {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (first : HomogeneousCut (K := K) (firstElement P a))
    (firstGrades : first.grade = hypersurfaceGrade P) (T : Submodule K (RingOf P)) (l j : ℕ) :
    preselectedCutImage P a T l j = cutImage first T l j := by
  rw [cutImage, restrictCut, LinearMap.range_domRestrict, preselectedCutImage, cutSubspace, firstGrades]
  rfl

/-- These are the exact maps whose ranks must be maximal. -/
def planeFamily {b : ℕ} (P : H AmbientVars K b) (T : ℕ → Submodule K (RingOf P)) (l j : ℕ)
    (a : PlaneParameters K) :
    hypersurfaceGrade P ((l : ℤ) - j) →ₗ[K] RingOf P ⧸ T l :=
  powerMap _ _ j (firstElement P a)

def lineFamily {b : ℕ} (P : H AmbientVars K b) (T : ℕ → Submodule K (RingOf P))
    (a : PlaneParameters K) (l j i : ℕ) (z : LineParameters K) :
    planeGrade P a (((l - j : ℕ) : ℤ) - i) →ₗ[K]
      CutAlgebra (firstElement P a) ⧸ preselectedCutImage P a (T l) l j :=
  powerMap _ _ i (secondElement P a z)

private theorem affine_powerMap_polynomial {B V : Type*} [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V] (source target : Submodule K B) (j : ℕ)
    (base : B) (variation : V →ₗ[K] B) :
    PolynomialOnLines (fun v : V => powerMap source target j (base + variation v)) := by
  intro x y
  let D : Submodule K B := ⊤
  obtain ⟨A, N, h⟩ := powerMap_polynomial D source target j
    ⟨base + variation x, trivial⟩ ⟨variation y, trivial⟩
  refine ⟨A, N, fun s => ?_⟩
  have eq := h s
  change powerMap source target j (base + variation x + s • variation y) = _ at eq
  change powerMap source target j (base + variation (x + s • y)) = _
  rw [map_add, map_smul, ← add_assoc]
  exact eq

theorem planeFamily_polynomial {b : ℕ} (P : H AmbientVars K b)
    (T : ℕ → Submodule K (RingOf P)) (l j : ℕ) : PolynomialOnLines (planeFamily P T l j) := by
  let f := (hypersurfaceMk P).toLinearMap.comp planeVariation
  have form (a : PlaneParameters K) : firstElement P a =
      hypersurfaceMk P (X (Sum.inr 1)) + f a := by
    rw [firstElement, planeForm_affine, map_add]
    rfl
  have func : planeFamily P T l j =
      (fun a => powerMap (hypersurfaceGrade P ((l : ℤ) - j)) (T l) j
        (hypersurfaceMk P (X (Sum.inr 1)) + f a)) := funext fun a => by rw [planeFamily, form]
  rw [func]
  exact affine_powerMap_polynomial _ _ _ _ _

theorem lineFamily_polynomial {b : ℕ} (P : H AmbientVars K b)
    (T : ℕ → Submodule K (RingOf P)) (a : PlaneParameters K) (l j i : ℕ) :
    PolynomialOnLines (lineFamily P T a l j i) := by
  let f := ((planeMk P a).toLinearMap.comp (hypersurfaceMk P).toLinearMap).comp lineVariation
  have form (z : LineParameters K) : secondElement P a z =
      planeMk P a (hypersurfaceMk P (X (Sum.inr 0))) + f z := by
    rw [secondElement, lineForm_affine, map_add, map_add]
    rfl
  have func : lineFamily P T a l j i =
      (fun z => powerMap (planeGrade P a (((l - j : ℕ) : ℤ) - i))
        (preselectedCutImage P a (T l) l j) i (planeMk P a (hypersurfaceMk P (X (Sum.inr 0))) + f z)) :=
    funext fun z => by rw [lineFamily, form]
  rw [func]
  exact affine_powerMap_polynomial _ _ _ _ _

theorem planeGrade_finite {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (d : ℤ) :
    Module.Finite K (planeGrade P a d) := by
  let _ := hypersurfaceGrade_finite P d
  rw [planeGrade, ← LinearMap.range_domRestrict]
  infer_instance

/-- The two simultaneous families of actual maxima can be placed in any
original nonempty graph open. The plane is chosen first, then its line. -/
theorem exists_actual_rank_maximal_flag [Infinite K] {b : ℕ} (P : H AmbientVars K b)
    (T : ℕ → Submodule K (RingOf P)) (k : ℕ) (q : MvPolynomial Chart K) (q_ne : q ≠ 0) :
    ∃ (a : PlaneParameters K) (z : LineParameters K), MvPolynomial.eval (flagPoint a z) q ≠ 0 ∧
      (∀ l ≤ k, ∀ j ≤ k + 1, a ∈ RankMaximum (planeFamily P T l j)) ∧
      (∀ l ≤ k, ∀ j ≤ k, ∀ i ≤ k + 1, z ∈ RankMaximum (lineFamily P T a l j i)) := by
  let planes := (range (k + 1)).product (range (k + 2))
  let lines := (range (k + 1)).product ((range (k + 1)).product (range (k + 2)))
  let pSet (ij : ℕ × ℕ) := RankMaximum (planeFamily P T ij.1 ij.2)
  let lSet (a : PlaneParameters K) (ijl : ℕ × ℕ × ℕ) :=
    RankMaximum (lineFamily P T a ijl.1 ijl.2.1 ijl.2.2)
  obtain ⟨a, z, opened, allPlanes, allLines⟩ :=
    choose_flag_with_conditions q q_ne planes pSet
      (fun ij _ => let _ := hypersurfaceGrade_finite P ((ij.1 : ℤ) - ij.2)
        ; rankMaximum_certified (planeFamily_polynomial P T ij.1 ij.2))
      (fun ij _ => let _ := hypersurfaceGrade_finite P ((ij.1 : ℤ) - ij.2); maximum_rank_exists _)
      lines lSet
      (fun a ijl _ => let _ := planeGrade_finite P a (((ijl.1 - ijl.2.1 : ℕ) : ℤ) - ijl.2.2)
        ; rankMaximum_certified (lineFamily_polynomial P T a ijl.1 ijl.2.1 ijl.2.2))
      (fun a ijl _ => let _ := planeGrade_finite P a (((ijl.1 - ijl.2.1 : ℕ) : ℤ) - ijl.2.2)
        ; maximum_rank_exists _)
  refine ⟨a, z, opened, ?_, ?_⟩
  · intro l hl j hj
    exact allPlanes (l, j) (mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩)
  · intro l hl j hj i hi
    apply allLines (l, j, i)
    change (l, (j, i)) ∈ (range (k + 1)).product ((range (k + 1)).product (range (k + 2)))
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),
      (show (j, i) ∈ (range (k + 1)).product (range (k + 2)) from
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj), mem_range.mpr (Nat.lt_succ_of_le hi)⟩)⟩

theorem planeVariation_horizontal (c : Fin 2) :
    planeVariation (Pi.single (planeLeft c) (1 : K)) = -X (Sum.inl c) := by
  fin_cases c <;> simp [planeVariation, planeLeft]

theorem lineVariation_horizontal (c : Fin 2) :
    lineVariation (Pi.single c (1 : K)) = -X (Sum.inl c) := by
  fin_cases c <;> simp [lineVariation]

/-- The actual chart gauge contains the whole required affine perturbation
in the surviving horizontal direction. -/
theorem firstElement_horizontal {b : ℕ} (P : H AmbientVars K b)
    (a : PlaneParameters K) (c : Fin 2) (s : K) :
    firstElement P (a - s • Pi.single (planeLeft c) 1) =
      firstElement P a + s • hypersurfaceMk P (X (Sum.inl c)) := by
  simp only [firstElement, planeForm_affine, map_sub, map_smul, planeVariation_horizontal,
    smul_neg, sub_neg_eq_add, map_add, add_assoc]

theorem secondElement_horizontal {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (c : Fin 2) (s : K) :
    secondElement P a (z - s • Pi.single c 1) =
      secondElement P a z + s • planeMk P a (hypersurfaceMk P (X (Sum.inl c))) := by
  simp only [secondElement, lineForm_affine, map_sub, map_smul, lineVariation_horizontal,
    smul_neg, sub_neg_eq_add, map_add, add_assoc]

/-- The first selected maximum gives the actual derivative condition
along each of the two surviving horizontal directions. -/
theorem first_cutFamily_maximum {b : ℕ} (P : H AmbientVars K b) (T : ℕ → Submodule K (RingOf P))
    (a : PlaneParameters K) (first : HomogeneousCut (K := K) (firstElement P a))
    (firstGrades : first.grade = hypersurfaceGrade P) (l j : ℕ)
    (maximum : a ∈ RankMaximum (planeFamily P T l j)) (c : Fin 2) (s : K) :
    Module.finrank K (cutFamily first (T l) l j (hypersurfaceMk P (X (Sum.inl c))) s).range ≤
      Module.finrank K (cutFamily first (T l) l j (hypersurfaceMk P (X (Sum.inl c))) 0).range := by
  have compare := maximum (a - s • Pi.single (planeLeft c) 1)
  rw [planeFamily, planeFamily, firstElement_horizontal] at compare
  change Module.finrank K (powerMap (first.grade ((l : ℤ) - j)) (T l) j
      (firstElement P a + s • hypersurfaceMk P (X (Sum.inl c)))).range ≤
    Module.finrank K (powerMap (first.grade ((l : ℤ) - j)) (T l) j
      (firstElement P a + (0 : K) • hypersurfaceMk P (X (Sum.inl c)))).range
  have atZero : firstElement P a + (0 : K) • hypersurfaceMk P (X (Sum.inl c)) = firstElement P a := by
    rw [zero_smul, add_zero]
  rw [firstGrades, atZero]
  exact compare

/-- The second selected maximum gives the actual derivative condition
on each genuine filtered plane subspace. -/
theorem second_cutFamily_maximum {b : ℕ} (P : H AmbientVars K b) (T : ℕ → Submodule K (RingOf P))
    (a : PlaneParameters K) (z : LineParameters K) (first : HomogeneousCut (K := K) (firstElement P a))
    (second : HomogeneousCut (K := K) (secondElement P a z))
    (firstGrades : first.grade = hypersurfaceGrade P) (secondGrades : second.grade = planeGrade P a)
    (l j i : ℕ) (maximum : z ∈ RankMaximum (lineFamily P T a l j i)) (c : Fin 2) (s : K) :
    Module.finrank K (cutFamily second (cutImage first (T l) l j) (l - j) i
      (planeMk P a (hypersurfaceMk P (X (Sum.inl c)))) s).range ≤
      Module.finrank K (cutFamily second (cutImage first (T l) l j) (l - j) i
      (planeMk P a (hypersurfaceMk P (X (Sum.inl c)))) 0).range := by
  have compare := maximum (z - s • Pi.single c 1)
  rw [lineFamily, lineFamily, secondElement_horizontal,
    preselectedCutImage_eq P a first firstGrades] at compare
  let direction := planeMk P a (hypersurfaceMk P (X (Sum.inl c)))
  change Module.finrank K (powerMap (second.grade (((l - j : ℕ) : ℤ) - i))
      (cutImage first (T l) l j) i (secondElement P a z + s • direction)).range ≤
    Module.finrank K (powerMap (second.grade (((l - j : ℕ) : ℤ) - i))
      (cutImage first (T l) l j) i (secondElement P a z + (0 : K) • direction)).range
  have atZero : secondElement P a z + (0 : K) • direction = secondElement P a z := by
    rw [zero_smul, add_zero]
  rw [secondGrades, atZero]
  exact compare

end

end KiwiLean.R402.FixedFlagRankPlacement
