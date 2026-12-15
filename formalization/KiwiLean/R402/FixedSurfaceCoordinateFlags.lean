module

public import KiwiLean.R402.FixedSurfaceHypersurfaceCut

@[expose] public section

/-!
# R402 §5: actual coordinate quotient charts

Setting a chosen coordinate to zero identifies the corresponding cut
of a principal homogeneous quotient with the hypersurface defined by
the restricted equation. The identification is proved by the two
quotient universal properties and respects every homogeneous grade.
Repeated twice, this gives an explicit four-variable → two-variable
chart and two regular cuts whenever the binary restriction is nonzero.
The selection of this chart from projective incidence remains separate.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceCoordinateFlags

open MvPolynomial FixedSurfaceCutRanks FixedSurfaceHypersurfaceCut
open R401.ApolarTrace

noncomputable section

variable {K σ : Type*} [Field K]

/-- Specialize the newly adjoined variable to zero. -/
def dropCoordinate : MvPolynomial (Option σ) K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.aeval (fun i => i.elim 0 MvPolynomial.X)

@[simp] theorem dropCoordinate_none :
    dropCoordinate (MvPolynomial.X none : MvPolynomial (Option σ) K) = 0 := by
  simp [dropCoordinate]

@[simp] theorem dropCoordinate_some (i : σ) :
    dropCoordinate (MvPolynomial.X (some i) : MvPolynomial (Option σ) K) = MvPolynomial.X i := by
  simp [dropCoordinate]

theorem dropCoordinate_isHomogeneous {n : ℕ} {F : MvPolynomial (Option σ) K}
    (hom : F.IsHomogeneous n) : (dropCoordinate F).IsHomogeneous n := by
  have one (i : Option σ) : (i.elim 0 MvPolynomial.X : MvPolynomial σ K).IsHomogeneous 1 := by
    cases i
    · exact isHomogeneous_zero σ K 1
    · exact isHomogeneous_X K _
  simpa only [dropCoordinate, one_mul] using hom.aeval (fun i => i.elim 0 MvPolynomial.X) one

/-- The true restricted homogeneous equation, allowed to be zero. -/
def restrictEquation {b : ℕ} (P : H (Option σ) K b) : H σ K b :=
  ⟨dropCoordinate P.val, dropCoordinate_isHomogeneous P.property⟩

theorem dropCoordinate_rename (F : MvPolynomial σ K) :
    dropCoordinate (rename some F) = F := by
  have retraction : (dropCoordinate (K := K) (σ := σ)).comp (rename some) = AlgHom.id K _ := by
    ext i
    simp
  exact DFunLike.congr_fun retraction F

/-- If an algebra map already sends X_none to zero, it factors through
specialization on every polynomial. -/
theorem dropCoordinate_eq_of_kills {A : Type*} [CommRing A] [Algebra K A]
    (read : MvPolynomial (Option σ) K →ₐ[K] A) (kills : read (MvPolynomial.X none) = 0)
    (F : MvPolynomial (Option σ) K) :
    read (rename some (dropCoordinate F)) = read F := by
  have eq : (read.comp (rename some)).comp dropCoordinate = read := by
    ext i
    cases i
    · simpa using kills.symm
    · simp
  exact DFunLike.congr_fun eq F

theorem coordinate_dvd_iff_drop_zero (P : MvPolynomial (Option σ) K) :
    MvPolynomial.X none ∣ P ↔ dropCoordinate P = 0 := by
  constructor
  · rintro ⟨F, rfl⟩
    rw [map_mul, dropCoordinate_none, zero_mul]
  · intro zero
    let q := Ideal.Quotient.mkₐ K (Ideal.span {(MvPolynomial.X none : MvPolynomial (Option σ) K)})
    have kills : q (MvPolynomial.X none) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have eq := dropCoordinate_eq_of_kills q kills P
    rw [zero, map_zero, map_zero] at eq
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp eq.symm)

abbrev coordinateElement {b : ℕ} (P : H (Option σ) K b) : RingOf P :=
  hypersurfaceMk P (MvPolynomial.X none)

/-- The composite ambient projection to the actual coordinate cut. -/
def toCoordinateCut {b : ℕ} (P : H (Option σ) K b) :
    MvPolynomial (Option σ) K →ₐ[K] CutAlgebra (coordinateElement P) :=
  (Ideal.Quotient.mkₐ K (Ideal.span {coordinateElement P})).comp (hypersurfaceMk P)

@[simp] theorem toCoordinateCut_none {b : ℕ} (P : H (Option σ) K b) :
    toCoordinateCut P (MvPolynomial.X none) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

@[simp] theorem toCoordinateCut_equation {b : ℕ} (P : H (Option σ) K b) :
    toCoordinateCut P P.val = 0 := by
  have eq : hypersurfaceMk P P.val = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [toCoordinateCut, AlgHom.comp_apply, eq, map_zero]

/-- Restriction descends through the first principal quotient. -/
def restrictPrincipal {b : ℕ} (P : H (Option σ) K b) :
    RingOf P →ₐ[K] RingOf (restrictEquation P) :=
  Ideal.Quotient.liftₐ _ ((hypersurfaceMk (restrictEquation P)).comp dropCoordinate) (by
    intro F hF
    obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.mp hF
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [map_mul]
    exact Ideal.mem_span_singleton.mpr ⟨dropCoordinate G, rfl⟩)

@[simp] theorem restrictPrincipal_mk {b : ℕ} (P : H (Option σ) K b) (F : MvPolynomial (Option σ) K) :
    restrictPrincipal P (hypersurfaceMk P F) = hypersurfaceMk (restrictEquation P) (dropCoordinate F) := rfl

/-- The forward map from the actual cut to the restricted polynomial quotient. -/
def coordinateForward {b : ℕ} (P : H (Option σ) K b) :
    CutAlgebra (coordinateElement P) →ₐ[K] RingOf (restrictEquation P) :=
  Ideal.Quotient.liftₐ _ (restrictPrincipal P) (by
    intro F hF
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hF
    rw [map_mul, restrictPrincipal_mk, dropCoordinate_none, map_zero, zero_mul])

@[simp] theorem coordinateForward_mk {b : ℕ} (P : H (Option σ) K b) (F : MvPolynomial (Option σ) K) :
    coordinateForward P (toCoordinateCut P F) = hypersurfaceMk (restrictEquation P) (dropCoordinate F) := rfl

/-- Insert the surviving variables, then pass to the two actual quotients. -/
def coordinateBackward {b : ℕ} (P : H (Option σ) K b) :
    RingOf (restrictEquation P) →ₐ[K] CutAlgebra (coordinateElement P) :=
  Ideal.Quotient.liftₐ _ ((toCoordinateCut P).comp (rename some)) (by
    intro F hF
    obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.mp hF
    rw [map_mul, AlgHom.comp_apply]
    change toCoordinateCut P (rename some (dropCoordinate P.val)) * _ = 0
    rw [dropCoordinate_eq_of_kills (toCoordinateCut P) (toCoordinateCut_none P),
      toCoordinateCut_equation, zero_mul])

@[simp] theorem coordinateBackward_mk {b : ℕ} (P : H (Option σ) K b) (F : MvPolynomial σ K) :
    coordinateBackward P (hypersurfaceMk (restrictEquation P) F) = toCoordinateCut P (rename some F) := rfl

theorem toCoordinateCut_surjective {b : ℕ} (P : H (Option σ) K b) :
    Function.Surjective (toCoordinateCut P) := by
  intro u
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact ⟨F, rfl⟩

/-- Cutting the principal quotient by the selected coordinate is identical
to first setting it to zero in the actual equation. -/
def coordinateEquiv {b : ℕ} (P : H (Option σ) K b) :
    CutAlgebra (coordinateElement P) ≃ₐ[K] RingOf (restrictEquation P) :=
  AlgEquiv.ofBijective (coordinateForward P)
    ⟨(show Function.LeftInverse (coordinateBackward P) (coordinateForward P) from by
        intro u
        obtain ⟨F, rfl⟩ := toCoordinateCut_surjective P u
        rw [coordinateForward_mk, coordinateBackward_mk]
        exact dropCoordinate_eq_of_kills (toCoordinateCut P) (toCoordinateCut_none P) F).injective,
      (show Function.RightInverse (coordinateBackward P) (coordinateForward P) from by
        intro u
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective u
        change coordinateForward P (coordinateBackward P (hypersurfaceMk (restrictEquation P) F)) =
          hypersurfaceMk (restrictEquation P) F
        rw [coordinateBackward_mk, coordinateForward_mk, dropCoordinate_rename]).surjective⟩

@[simp] theorem coordinateEquiv_mk {b : ℕ} (P : H (Option σ) K b) (F : MvPolynomial (Option σ) K) :
    coordinateEquiv P (toCoordinateCut P F) = hypersurfaceMk (restrictEquation P) (dropCoordinate F) := rfl

/-- Preserves actual, not merely numerically equal, homogeneous grade spaces. -/
theorem coordinateEquiv_preserves_grade {b : ℕ} (P : H (Option σ) K b) (d : ℤ)
    (v : RingOf P) (vIn : v ∈ hypersurfaceGrade P d) :
    coordinateEquiv P ((Ideal.Quotient.mkₐ K (Ideal.span {coordinateElement P})) v) ∈
      hypersurfaceGrade (restrictEquation P) d := by
  by_cases neg : d < 0
  · rw [hypersurfaceGrade_negative P d neg] at vIn
    rw [(Submodule.mem_bot K).mp vIn, map_zero, map_zero]
    exact Submodule.zero_mem _
  have nonneg : 0 ≤ d := Int.not_lt.mp neg
  rw [hypersurfaceGrade_nonnegative P d nonneg] at vIn
  rw [hypersurfaceGrade_nonnegative (restrictEquation P) d nonneg]
  obtain ⟨F, hF, rfl⟩ := vIn
  refine ⟨dropCoordinate F, dropCoordinate_isHomogeneous hF, ?_⟩
  exact (coordinateEquiv_mk P F).symm

section Transport

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- Transport a graded regular cut along an actual algebra equivalence. -/
def transportCut (e : A ≃ₐ[K] B) (x : A) (data : HomogeneousCut (K := K) (e x)) :
    HomogeneousCut (K := K) x where
  grade d := (data.grade d).comap e.toLinearMap
  finite d := by
    let _ := data.finite d
    let f : ((data.grade d).comap e.toLinearMap) →ₗ[K] data.grade d :=
      (e.toLinearMap.domRestrict _).codRestrict _ (fun v => v.property)
    exact Module.Finite.of_injective f (fun v w h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  negative d hd := by
    rw [data.negative d hd, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr e.injective]
  injective := by
    intro u v eq
    apply e.injective
    apply data.injective
    simpa only [map_mul] using congrArg e eq
  mul_grade d v hv := by
    change e (x * v) ∈ data.grade (d + 1)
    rw [map_mul]
    exact data.mul_grade d (e v) hv
  divide_grade d v hv dvd := by
    obtain ⟨w, hW, eq⟩ := data.divide_grade d (e v) hv (map_dvd e dvd)
    refine ⟨e.symm w, ?_, ?_⟩
    · change e (e.symm w) ∈ data.grade (d - 1)
      rwa [e.apply_symm_apply]
    · apply e.injective
      rwa [map_mul, e.apply_symm_apply]

/-- Changing the chosen cut representative by equality does not change its grade spaces. -/
def castCut {x y : B} (eq : x = y) (data : HomogeneousCut (K := K) y) :
    HomogeneousCut (K := K) x :=
  eq.symm ▸ data

@[simp] theorem castCut_grade {x y : B} (eq : x = y)
    (data : HomogeneousCut (K := K) y) (d : ℤ) : (castCut eq data).grade d = data.grade d := by
  subst x
  rfl

end Transport

section Binary

abbrev FlagVariables := Option (Option (Fin 2))

/-- The actual binary equation after the two explicit coordinate restrictions. -/
abbrev binaryEquation {b : ℕ} (P : H FlagVariables K b) : H (Fin 2) K b :=
  restrictEquation (restrictEquation P)

/-- The image of the second omitted variable in the first cut ring. -/
def secondCoordinate {b : ℕ} (P : H FlagVariables K b) : CutAlgebra (coordinateElement P) :=
  toCoordinateCut P (MvPolynomial.X (some none))

@[simp] theorem coordinateEquiv_second {b : ℕ} (P : H FlagVariables K b) :
    coordinateEquiv P (secondCoordinate P) = coordinateElement (restrictEquation P) := by
  rw [secondCoordinate, coordinateEquiv_mk, dropCoordinate_some]

/-- The actual two-cut chart is the principal binary polynomial quotient. -/
def binaryChart {b : ℕ} (P : H FlagVariables K b) :
    CutAlgebra (secondCoordinate P) ≃ₐ[K] RingOf (binaryEquation P) :=
  (Ideal.quotientEquivAlg (Ideal.span {secondCoordinate P})
    (Ideal.span {coordinateElement (restrictEquation P)}) (coordinateEquiv P) (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun z => Ideal.span {z}) (coordinateEquiv_second P).symm)).trans
    (coordinateEquiv (restrictEquation P))

theorem binaryChart_mk {b : ℕ} (P : H FlagVariables K b) (v : CutAlgebra (coordinateElement P)) :
    binaryChart P ((Ideal.Quotient.mkₐ K (Ideal.span {secondCoordinate P})) v) =
      coordinateEquiv (restrictEquation P)
        ((Ideal.Quotient.mkₐ K (Ideal.span {coordinateElement (restrictEquation P)})) (coordinateEquiv P v)) := rfl

@[simp] theorem binaryChart_mk_mk {b : ℕ} (P : H FlagVariables K b)
    (F : MvPolynomial FlagVariables K) :
    binaryChart P ((Ideal.Quotient.mkₐ K (Ideal.span {secondCoordinate P})) (toCoordinateCut P F)) =
      hypersurfaceMk (binaryEquation P) (dropCoordinate (dropCoordinate F)) := by
  rw [binaryChart_mk, coordinateEquiv_mk]
  exact coordinateEquiv_mk (restrictEquation P) (dropCoordinate F)

theorem firstEquation_nonzero {b : ℕ} (P : H FlagVariables K b)
    (binaryNonzero : (binaryEquation P).val ≠ 0) :
    (restrictEquation P).val ≠ 0 := by
  intro zero
  apply binaryNonzero
  change dropCoordinate (restrictEquation P).val = 0
  rw [zero, map_zero]

/-- A nonzero binary restriction certifies the actual first coordinate cut:
if the omitted variable divided P, both restrictions would vanish. -/
def chartFirstCut {b : ℕ} (P : H FlagVariables K b) (binaryNonzero : (binaryEquation P).val ≠ 0) :
    HomogeneousCut (K := K) (coordinateElement P) :=
  coordinateHypersurfaceCut P none (fun dvd =>
    firstEquation_nonzero P binaryNonzero ((coordinate_dvd_iff_drop_zero P.val).mp dvd))

/-- The same nonvanishing certifies the second regular cut, transported
from the plane polynomial quotient along the actual first chart. -/
def chartSecondCut {b : ℕ} (P : H FlagVariables K b) (binaryNonzero : (binaryEquation P).val ≠ 0) :
    HomogeneousCut (K := K) (secondCoordinate P) :=
  transportCut (coordinateEquiv P) (secondCoordinate P) (castCut (coordinateEquiv_second P)
    (coordinateHypersurfaceCut (restrictEquation P) none (fun dvd =>
      binaryNonzero ((coordinate_dvd_iff_drop_zero (restrictEquation P).val).mp dvd))))

/-- The chart coefficient equivalence identifies the pulled-back second
grade. The regularity proof transports unchanged. -/
theorem chartSecondGrade {b : ℕ} (P : H FlagVariables K b)
    (binaryNonzero : (binaryEquation P).val ≠ 0) (d : ℤ) :
    (chartSecondCut P binaryNonzero).grade d =
      (hypersurfaceGrade (restrictEquation P) d).comap (coordinateEquiv P).toLinearMap := by
  simp only [chartSecondCut, transportCut, castCut_grade]
  rfl

theorem chart_first_grades {b : ℕ} (P : H FlagVariables K b)
    (binaryNonzero : (binaryEquation P).val ≠ 0) (T : Submodule K (RingOf P))
    (l j : ℕ) (hj : j ≤ l) :
    cutImage (chartFirstCut P binaryNonzero) T l j ≤ (chartSecondCut P binaryNonzero).grade (l - j : ℕ) := by
  rintro _ ⟨v, rfl⟩
  rw [chartSecondGrade]
  have intDegree : ((l - j : ℕ) : ℤ) = (l : ℤ) - j := by omega
  rw [intDegree]
  exact coordinateEquiv_preserves_grade P _ v.val v.property.1

theorem binaryChart_preserves_second_grade {b : ℕ} (P : H FlagVariables K b)
    (binaryNonzero : (binaryEquation P).val ≠ 0) (d : ℤ)
    (v : CutAlgebra (coordinateElement P)) (vIn : v ∈ (chartSecondCut P binaryNonzero).grade d) :
    binaryChart P ((Ideal.Quotient.mkₐ K (Ideal.span {secondCoordinate P})) v) ∈
      hypersurfaceGrade (binaryEquation P) d := by
  rw [chartSecondGrade] at vIn
  rw [binaryChart_mk]
  exact coordinateEquiv_preserves_grade (restrictEquation P) d (coordinateEquiv P v) vIn

end Binary

end

end KiwiLean.R402.FixedSurfaceCoordinateFlags
