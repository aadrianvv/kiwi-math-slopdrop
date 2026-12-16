import KiwiLean.R402.ApolarUnimodality
import KiwiLean.R401.InverseSystemQuotient

/-!
# R402: unimodality of the original standard graded Gorenstein algebra

Choose four actual generators, padding a basis of degree one by zeros if necessary. Evaluation
surjects on each homogeneous piece. The original perfect trace
identifies the homogeneous evaluation kernel with the apolar ideal
of its pulled-back top trace. Thus the formalized apolar theorem
controls the Hilbert vector of the given algebra, without assuming
that the user has chosen an inverse-system presentation.
-/

set_option autoImplicit false

namespace KiwiLean.R402.CodimensionFourUnimodality

open scoped BigOperators
open MvPolynomial Module
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient
open R401.PencilCost R401.PencilNecessity R402.ApolarChartFamily
open R402.ApolarUnimodality R402.HyperplaneSequence

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {d : ℕ}

/-- A real four-generator presentation, including linear relations. -/
structure FourGenerators (S : GradedSource K A d) where
  coordinate : Vars → S.piece 1
  spans : Submodule.span K (Set.range (fun v => (coordinate v : A))) = S.piece 1

theorem evalGenerated_map (S : GradedSource K A d) (e : FourGenerators S) (r : ℕ) :
    (H Vars K r).map (MvPolynomial.aeval (fun v => (e.coordinate v : A))).toLinearMap = S.piece r := by
  let ev : MvPolynomial Vars K →ₐ[K] A := MvPolynomial.aeval (fun v => (e.coordinate v : A))
  have one : (H Vars K 1).map ev.toLinearMap = S.piece 1 := by
    change (MvPolynomial.homogeneousSubmodule Vars K 1).map ev.toLinearMap = _
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span]
    have image : ev.toLinearMap '' Set.range MvPolynomial.X = Set.range (fun v => (e.coordinate v : A)) := by
      rw [← Set.range_comp]
      congr 1
      funext v
      exact MvPolynomial.aeval_X _ _
    rw [image, e.spans]
  change (MvPolynomial.homogeneousSubmodule Vars K r).map ev.toLinearMap = _
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow, one, S.generated]

def gradedEvalGenerated (S : GradedSource K A d) (e : FourGenerators S) (r : ℕ) :
    H Vars K r →ₗ[K] S.piece r :=
  ((MvPolynomial.aeval (fun v => (e.coordinate v : A))).toLinearMap.domRestrict (H Vars K r)).codRestrict
    (S.piece r) (fun p => by
      rw [← evalGenerated_map S e r]
      exact ⟨p.val,p.property,rfl⟩)

theorem gradedEvalGenerated_surjective (S : GradedSource K A d) (e : FourGenerators S) (r : ℕ) :
    Function.Surjective (gradedEvalGenerated S e r) := by
  intro a
  have lift : a.val ∈ (H Vars K r).map (MvPolynomial.aeval (fun v => (e.coordinate v : A))).toLinearMap := by
    rw [evalGenerated_map]
    exact a.property
  obtain ⟨p,hp,eq⟩ := lift
  exact ⟨⟨p,hp⟩,Subtype.ext eq⟩

def originalTop (S : GradedSource K A d) (e : FourGenerators S) : H Vars K d →ₗ[K] K :=
  S.trace.comp ((S.piece d).subtype.comp (gradedEvalGenerated S e d))

theorem originalTop_product (S : GradedSource K A d) (e : FourGenerators S)
    {r : ℕ} (within : r ≤ d) (F : H Vars K r) (G : H Vars K (d-r)) :
    extendTop (originalTop S e) (F.val * G.val) =
      S.trace ((gradedEvalGenerated S e r F : A) * (gradedEvalGenerated S e (d-r) G : A)) := by
  let Q : H Vars K d := ⟨F.val * G.val,by
    have h := (show F.val.IsHomogeneous r from F.property).mul G.property
    rwa [Nat.add_sub_of_le within] at h⟩
  calc
    _ = originalTop S e Q := extendTop_at_top _ Q
    _ = _ := by
      change S.trace (MvPolynomial.aeval (fun v => (e.coordinate v : A)) (F.val * G.val)) =
        S.trace (MvPolynomial.aeval (fun v => (e.coordinate v : A)) F.val *
          MvPolynomial.aeval (fun v => (e.coordinate v : A)) G.val)
      rw [map_mul]

/-- Perfect pairing of the original pieces, not an assumed apolar
presentation, identifies the precise homogeneous relation ideal. -/
theorem originalTop_apolar_iff_eval_zero (S : GradedSource K A d) (e : FourGenerators S)
    {r : ℕ} (within : r ≤ d) (F : H Vars K r) :
    F.val ∈ apolarIdeal (originalTop S e) ↔ gradedEvalGenerated S e r F = 0 := by
  rw [apolar_mem_iff_complement (originalTop S e) F.property]
  constructor
  · intro vanishes
    apply Subtype.ext
    have perfect := S.perfect r within
    refine perfect (gradedEvalGenerated S e r F).property (Submodule.zero_mem _) ?_
    apply LinearMap.ext
    intro y
    obtain ⟨G,asPolynomial⟩ := gradedEvalGenerated_surjective S e (d-r) y
    have h := vanishes G
    rw [originalTop_product S e within F G, asPolynomial] at h
    change S.trace ((gradedEvalGenerated S e r F : A) * y.val) = S.trace (0 * y.val)
    rw [zero_mul,map_zero]
    exact h
  · intro zero G
    rw [originalTop_product S e within F G, zero, Submodule.coe_zero,zero_mul,map_zero]

theorem originalTop_nonzero [FiniteDimensional K A] (S : GradedSource K A d)
    (e : FourGenerators S) : originalTop S e ≠ 0 := by
  intro zero
  have soclePos : 0 < finrank K (S.piece d) := by rw [S.top_dimension]; decide
  let _ : Nontrivial (S.piece d) := Module.finrank_pos_iff.mp soclePos
  obtain ⟨w, nonzero⟩ := exists_ne (0 : S.piece d)
  obtain ⟨F,evaluates⟩ := gradedEvalGenerated_surjective S e d w
  have inIdeal : F.val ∈ apolarIdeal (originalTop S e) := by
    rw [zero]
    intro q
    simp [extendTop]
  exact nonzero (evaluates.symm.trans ((originalTop_apolar_iff_eval_zero S e le_rfl F).mp inIdeal))

theorem originalTop_hilbert_eq (S : GradedSource K A d) (e : FourGenerators S)
    {r : ℕ} (within : r ≤ d) :
    finrank K (quotientPiece (apolarIdeal (originalTop S e)) r) = finrank K (S.piece r) := by
  have ker : (gradedEvalGenerated S e r).ker = idealDegree (apolarIdeal (originalTop S e)) r := by
    ext F
    rw [LinearMap.mem_ker]
    exact (originalTop_apolar_iff_eval_zero S e within F).symm
  have exactRank := ((gradedEvalGenerated S e r).quotKerEquivOfSurjective (gradedEvalGenerated_surjective S e r)).finrank_eq
  rw [ker] at exactRank
  exact exactRank

variable [FiniteDimensional K A]

/-- A basis of size at most four can be used as the first coordinates,
and the unused coordinates are honest zero images of variables. -/
theorem exists_four_generators (S : GradedSource K A d) (codim : finrank K (S.piece 1) ≤ 4) :
    Nonempty (FourGenerators S) := by
  classical
  let n := finrank K (S.piece 1)
  let b := Module.finBasis K (S.piece 1)
  let pos : Vars ≃ Fin 4 := finSumFinEquiv
  let v (a : Vars) : S.piece 1 := if ha : (pos a).val < n then b ⟨(pos a).val,ha⟩ else 0
  refine ⟨⟨v, le_antisymm ?_ ?_⟩⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact (v a).property
  · have based := congrArg (fun U : Submodule K (S.piece 1) => U.map (S.piece 1).subtype) b.span_eq
    have exactly : Submodule.span K (Set.range (fun j => (b j : A))) = S.piece 1 := by
      simpa only [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp,
        Function.comp_def, Submodule.subtype_apply] using based
    apply exactly.symm.le.trans
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    let vj : Vars := pos.symm (Fin.castLE codim j)
    have vjPos : (pos vj).val = j.val := by simp [vj]
    have inRange : (pos vj).val < n := vjPos.symm ▸ j.isLt
    refine ⟨vj,?_⟩
    change (v vj).val = (b j).val
    have selected : v vj = b j := by
      have chooseBranch : v vj = b ⟨(pos vj).val,inRange⟩ :=
        dite_eq_left inRange
      rw [chooseBranch]
      exact congrArg b (Fin.ext vjPos)
    exact congrArg Subtype.val selected

variable [CharZero K]

/-- Ranked R402 in its full stated scope: ordinary unimodality for
a standard graded Artinian Gorenstein quotient of a polynomial ring
in four variables, including presentations with linear relations.
No auxiliary estimate or algebraic-closure hypothesis is assumed. -/
theorem graded_source_hilbert_unimodal (S : GradedSource K A d)
    (codim : finrank K (S.piece 1) ≤ 4) :
    (∀ i j, i ≤ j → j ≤ d/2 → finrank K (S.piece i) ≤ finrank K (S.piece j)) ∧
    (∀ i j, d/2 ≤ i → i ≤ j → j ≤ d → finrank K (S.piece j) ≤ finrank K (S.piece i)) := by
  obtain ⟨e⟩ := exists_four_generators S codim
  have proved := apolar_hilbert_unimodal_at_midpoint (originalTop S e) (originalTop_nonzero S e)
  refine ⟨?_,?_⟩
  · intro i j ij hj
    have le := proved.1 i j ij hj
    rwa [originalTop_hilbert_eq S e (by omega : i ≤ d),originalTop_hilbert_eq S e (by omega : j ≤ d)] at le
  · intro i j hi ij hj
    have le := proved.2 i j hi ij hj
    rwa [originalTop_hilbert_eq S e hj,originalTop_hilbert_eq S e (ij.trans hj)] at le

end

end KiwiLean.R402.CodimensionFourUnimodality
