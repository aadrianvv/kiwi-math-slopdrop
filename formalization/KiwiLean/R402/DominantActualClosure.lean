import KiwiLean.R402.DominantRootOpen
import KiwiLean.R402.DominantLabelPartition
import KiwiLean.R402.ActualFormalHermiteTrace
import KiwiLean.R402.AffineHermiteTopWeights
import KiwiLean.R402.MixedAffineTestBudget
import KiwiLean.R402.DominantTraceContradiction
import KiwiLean.R402.BaselineJetNumerics

/-!
# R402 §3–4: rule out any actual dominant factor

Choose the genuine non-dominant subproduct, including the original
infinity part. Open the chart once so that this subproduct and all
root-motion guards survive. On that chart the actual apolar trace
has uniform formal Hermite weights. Its dominant part has nonzero
top weights and determinant directions, and the whole fixed part
vanishes on every exact mixed test. The original jet-rank comparison
then contradicts the actual strict rank budget.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3

namespace KiwiLean.R402.DominantActualClosure

open scoped BigOperators
open MvPolynomial Finset Module
open R401.ApolarTrace R401.ApolarAlgebra
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction GenericChartRoot
open ChartFormalRoots LocalizedFormalChart RationalFactorLocalization
open FixedProjectiveEquation FixedSurfaceLineTrace DominantRootOpen GenericPoweredFactors
open DominantFixedFactor DominantSurfaceAtRoots DominantLabelPartition
open FormalHermiteInterpolation FormalHermiteWeights ActualFormalHermiteTrace AffineHermiteTopWeights
open PolynomialOpenSpan
open ChartJetFiltration MixedJetDifferential MixedJetProjection MixedJetLeadingTerm
open MixedJetActualTrace MixedJetChartSubstitution MixedStrataStack DominantTraceContradiction
open MixedAffineTestBudget BinaryApolarProfile BaselineJetNumerics R402.HyperplaneSequence
open SpecializedRootSlope FormalChartSlope

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

private theorem reindex_hermite {L : Type*} [Fintype L] {s : ℕ} (e : Fin s ≃ L)
    (m : L → ℕ) (n : Fin s → ℕ) (counts : ∀ j, n j+1 = m (e j))
    {S : Type*} [AddCommMonoid S] (f : (j : L) → Fin (m j) → S) :
    (∑ j : Fin s, ∑ i : Fin (n j+1), f (e j) (Fin.cast (counts j) i)) =
      ∑ j : L, ∑ i : Fin (m j), f j i := by
  calc
    _ = ∑ j : Fin s, ∑ i : Fin (m (e j)), f (e j) i := by
      apply Finset.sum_congr rfl
      intro j _
      exact Fintype.sum_equiv (finCongr (counts j)) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The selected minimal-degree equation cannot have a dominant
irreducible factor. All root, motion and actual mixed-trace premises
are proved here from the stated chart family and its equation. -/
theorem contradiction_of_actual_dominant_factor {d : ℕ} {ι : Type*} [Fintype ι]
    (top : H Vars K d →ₗ[K] K) (s b : ℕ) (e : Basis ι K (AlgebraOf top))
    (family : ι → ChartCoeffs K) (opened : ChartCoeffs K) (openNe : opened ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
      ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0)
    (p : Polynomial (ChartCoeffs K)) (pNe : p ≠ 0) (pFits : p.natDegree ≤ b)
    (equation : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
      ∃ Q : H (Fin 2) K b, Q.val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e family x)) ∧
        dehom Q.val = p.map (MvPolynomial.eval x))
    (least : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
      let G := binaryInverseForm top s (evaluatedVector e family x)
      G ≠ 0 ∧ firstBinaryOrder G = b)
    (positiveB : 0 < b) (small : 4*b < d-s+2)
    (budget : 2 * Module.finrank K (ambientTracePolynomial top s e family).range < (d-s+3).choose 3)
    (existsDom : ∃ i : Factor p, isDominant i) : False := by
  classical
  have inside : b ≤ d-s := by omega
  let β := p.natDegree
  let h := b-β
  let D := d-s-h
  have βle : β ≤ b := pFits
  have fit : β ≤ D := by dsimp [D,h]; omega
  have complement : D - β = d-s-b := by dsimp [D,h]; omega
  let Fixed := {i : Factor p // ¬ isDominant i}
  let g (i : Fixed) := i.val.val
  let m₀ (i : Factor p) := factorCount (rational p) i.val
  have pRatNe : rational p ≠ 0 := by
    intro zero
    exact pNe ((Polynomial.map_injective _ (IsFractionRing.injective (ChartCoeffs K) (FunctionField K)))
      (zero.trans (Polynomial.map_zero _).symm))
  have irreducible (i : Factor p) : Irreducible i.val ∧ i.val.Monic ∧ i.val ∣ rational p :=
    (factor_membership (rational p) pRatNe i.val).mp i.property
  obtain ⟨P₀,_,scale,scaleNe,fieldRead⟩ := exists_weighted_fixed_product g (fun i => m₀ i.val) h
    (fun i => (irreducible i.val).2.1) (fun i => i.property)
  have degreeP₀ : (projectiveRead P₀.val).natDegree = ∑ i : Fixed, m₀ i.val * (g i).natDegree := by
    calc
      _ = (fieldProjectiveRead P₀.val).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (ChartCoeffs K) (FunctionField K)) (projectiveRead P₀.val)).symm
      _ = _ := by
        rw [fieldRead, Polynomial.natDegree_C_mul scaleNe, Polynomial.natDegree_prod_of_monic _ _
          (fun i _ => ((irreducible i.val).2.1).pow _)]
        exact sum_congr rfl (fun i _ => ((irreducible i.val).2.1).natDegree_pow _)
  have readNe : projectiveRead P₀.val ≠ 0 := by
    intro zero
    have readZero : fieldProjectiveRead P₀.val = 0 := by
      change (projectiveRead P₀.val).map _ = 0
      rw [zero, Polynomial.map_zero]
    rw [fieldRead] at readZero
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr scaleNe)
      (Polynomial.monic_prod_of_monic _ _ (fun i _ => ((irreducible i.val).2.1).pow _)).ne_zero) readZero
  let prior := opened * (projectiveRead P₀.val).leadingCoeff
  have priorNe : prior ≠ 0 := mul_ne_zero openNe (Polynomial.leadingCoeff_ne_zero.mpr readNe)
  obtain ⟨q,qNe,F,base,localOpen,priorAtBase,recovers,lcUnit,_,monic,simple,disjoint,localSplit,rootCounts,motions⟩ :=
    choose_guarded_dominant_root_open p pNe prior priorNe
  have priorProduct : MvPolynomial.eval base opened *
      MvPolynomial.eval base (projectiveRead P₀.val).leadingCoeff ≠ 0 := by
    simpa only [prior,map_mul] using priorAtBase
  have openedBase := left_ne_zero_of_mul priorProduct
  have fixedBase := right_ne_zero_of_mul priorProduct
  have pBase : MvPolynomial.eval base p.leadingCoeff ≠ 0 := by
    have unit := (lcUnit.map (specializeAt base localOpen)).ne_zero
    rwa [specializeAt_on_polynomial] at unit
  let L := Label localOpen F
  let LL := LabelsOver localOpen F (fun i => isDominant i)
  let LR := LabelsOver localOpen F (fun i => ¬ isDominant i)
  let t : L → K := fun i => i.2.val
  let z (A : Chart → K) (i : L) := liftedRoot localOpen F A i
  let m (i : L) := m₀ i.1
  have mPos (i : L) : 0 < m i := count_positive i.1.property
  have formSplit (A : Chart → K) :
      p.map (chartFormalLine base A).toRingHom =
        Polynomial.C (chartFormalLine base A p.leadingCoeff) * product (z A) m := by
    have comp : (formalAt base A localOpen).comp (algebraMap (ChartCoeffs K) (Localization.Away q)) =
        (chartFormalLine base A).toRingHom := RingHom.ext (formalAt_on_polynomial base A localOpen)
    simpa only [Polynomial.map_map, comp,formalAt_on_polynomial, product,powerFactor,z,m,m₀] using localSplit A
  have totals : (∑ i : L, m i) = β := by
    let A : Chart → K := fun _ => 0
    have lc : chartFormalLine base A p.leadingCoeff ≠ 0 :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr
        (((constant_chartFormalLine base A p.leadingCoeff).symm ▸ pBase).isUnit)).ne_zero
    have deg := congrArg Polynomial.natDegree (formSplit A)
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ lc, Polynomial.natDegree_C_mul lc, product_natDegree] at deg
    exact deg.symm
  have degF (i : Factor p) : (F i).natDegree = i.val.natDegree :=
    ((monic i).natDegree_map (awayToFraction qNe)).symm.trans (congrArg Polynomial.natDegree (recovers i))
  have nondiag : Nonempty LL := by
    obtain ⟨i,hi⟩ := existsDom
    apply nonempty_labels_over_of_positive localOpen F monic simple (fun j => isDominant j) i hi
    rw [degF]
    exact (irreducible i).1.natDegree_pos
  have rightTotal : (∑ i : LR, m i.val) = (projectiveRead P₀.val).natDegree := by
    rw [degreeP₀]
    have byLabel := weighted_label_count localOpen F monic simple (fun i => ¬ isDominant i) m₀
    simpa only [m, g, degF] using byLabel
  have splitTotals : β = (∑ i : LL, m i.val) + ∑ i : LR, m i.val :=
    totals.symm.trans (label_sum_partition localOpen F (fun i => isDominant i) m)
  have fixedFormal (A : Chart → K) := fixed_product_formal_line qNe g (fun i => m₀ i.val)
    (fun i => F i.val) (fun i => recovers i.val) (fun i => (irreducible i.val).2.1)
    P₀.val fieldRead base A localOpen
  have noSmaller (r : ℕ) (earlier : r < b) :
      idealDegree (apolarIdeal (binaryInverseForm top s (evaluatedVector e family base))) r = ⊥ := by
    by_contra notBottom
    have smaller := (binary_ideal_ne_bot_iff _ r).mp notBottom
    have order := (least base openedBase).2
    have full := binary_full_before_first (binaryInverseForm top s (evaluatedVector e family base))
      (order.symm ▸ earlier)
    omega
  have distinct : Function.Injective t := joint_centers_injective localOpen F monic disjoint
  have centers (A : Chart → K) (i : L) : (z A i).constantCoeff = t i := (rootCounts A i).1
  obtain ⟨w,w₀,expands,closed,frozen⟩ := actual_formal_expansion top s D b e family opened openNe kills p
    fit inside complement equation base pBase z t m distinct centers formSplit
  have highest := highest_finite_weight_nonzero (binaryInverseForm top s (evaluatedVector e family base))
    inside βle (show D = d-s-(b-β) from rfl) t m mPos totals noSmaller w₀ closed
  let ns := Fintype.card LL
  let nu := Fintype.card LR
  let eL : Fin ns ≃ LL := (Fintype.equivFin LL).symm
  let eR : Fin nu ≃ LR := (Fintype.equivFin LR).symm
  let tL (i : Fin ns) := t (eL i).val
  let mL (i : Fin ns) := m (eL i).val - 1
  let mR (i : Fin nu) := m (eR i).val - 1
  let forms (i : Fin ns) := rootFirstCoefficients (closedMotion base localOpen
    (F (eL i).val.1) (tL i))
  have countL (i : Fin ns) : mL i+1 = m (eL i).val := Nat.sub_add_cancel (mPos (eL i).val)
  have countR (i : Fin nu) : mR i+1 = m (eR i).val := Nat.sub_add_cancel (mPos (eR i).val)
  let data : DominantHermiteData tL mL forms := {
    roots := fun A i => z A (eL i).val
    weights := fun A i j => w A (eL i).val (Fin.cast (countL i) j)
    topWeights := fun i => w₀ (eL i).val (Fin.cast (countL i) (Fin.last (mL i)))
    centers := fun A i => centers A (eL i).val
    linearParts := fun A i => (motions (eL i).val (eL i).property).2 A
    frozenWeights := fun A i => frozen A (eL i).val _ }
  let surface : FormalHermiteFamily (K := K) mR := {
    roots := fun A i => z A (eR i).val
    weights := fun A i j => w A (eR i).val (Fin.cast (countR i) j) }
  have domTotal : (∑ j, (mL j+1)) = ∑ i : LL, m i.val := by
    simp only [countL]
    exact Fintype.sum_equiv eL _ _ (fun _ => rfl)
  have sumLe : (∑ j, (mL j+1)) ≤ b := by
    rw [domTotal]
    omega
  have gradeFixed : h + (∑ i : Fixed, m₀ i.val * (g i).natDegree) = b - ∑ j, (mL j+1) := by
    rw [domTotal, ← degreeP₀, ← rightTotal]
    dsimp only [h]
    omega
  let F₀ : H Vars K (b - ∑ j, (mL j+1)) := ⟨P₀.val,gradeFixed ▸ P₀.property⟩
  have affineFixed : (projectiveRead F₀.val).natDegree + h ≤ b - ∑ j, (mL j+1) := by
    change (projectiveRead P₀.val).natDegree + h ≤ _
    rw [degreeP₀, ← gradeFixed]
    omega
  have surfaceFactors : SurfaceFactors base surface F₀ := by
    intro A j
    change (Polynomial.X - Polynomial.C (z A (eR j).val))^(mR j+1) ∣ graphLine base A P₀.val
    rw [countR]
    exact formal_power_dvd_fixed_surface localOpen F monic simple m₀ (fun i => ¬ isDominant i)
      P₀.val fixedFormal (eR j).val (eR j).property A
  have offSurface (j : Fin ns) : MvPolynomial.eval (frozenGraph base (tL j)) F₀ ≠ 0 :=
    frozenGraph_avoids_fixed_surface localOpen F monic disjoint m₀ (fun i => ¬ isDominant i)
      P₀.val fixedBase fixedFormal (eL j).val (not_not_intro (eL j).property)
  have domDistinct : Function.Injective tL := fun _ _ eq => eL.injective (Subtype.ext (distinct eq))
  have domPositive : 0 < ns := Fintype.card_pos_iff.mpr nondiag
  have domTop (i : Fin ns) : data.topWeights i ≠ 0 := highest (eL i).val
  have directions (i : Fin ns) : transverseDirection ![1,tL i] (forms i) ≠ 0 :=
    (motions (eL i).val (eL i).property).1
  have represents (a : Stratum) (ha : a ∈ roster (d-s) b ns) :
      MixedTraceRepresentation (ambientTracePolynomial top s e family) base data surface (order a) F₀
        (roster_ambient_grade domPositive ha mL sumLe) := by
    intro A H₀ Q
    let test := mixedAmbientGradeTest base tL mL (order a) F₀
      (roster_ambient_grade domPositive ha mL sumLe) H₀ Q
    have fitTest : (projectiveRead test.val).natDegree ≤ D :=
      mixed_test_affine_bound base tL mL (order a) F₀
        (roster_ambient_grade domPositive ha mL sumLe) affineFixed H₀ Q
    have eq := expands A test fitTest
    rw [label_sum_partition localOpen F (fun i => isDominant i)] at eq
    exact eq.trans (congrArg₂ (· + ·)
      (reindex_hermite eL (fun i => m i.val) mL countL (fun i j =>
        w A i.val j * ((Polynomial.derivative^[j.val]) (graphLine base A test.val)).eval (z A i.val))).symm
      (reindex_hermite eR (fun i => m i.val) mR countR (fun i j =>
        w A i.val j * ((Polynomial.derivative^[j.val]) (graphLine base A test.val)).eval (z A i.val))).symm)
  let G := binaryInverseForm top s (evaluatedVector e family base)
  have profileEq := (binary_first_order_profile G (least base openedBase).1).2.2.2.2
  have firstOrder : firstBinaryOrder G = b := (least base openedBase).2
  rw [firstOrder] at profileEq
  have baselineEq : baselineSum (d-s) b = ∑ n ∈ range (d-s+1), (n+1)*binaryHilbert G n := by
    unfold baselineSum
    apply sum_congr rfl
    intro n hn
    rw [profileEq n (by have := mem_range.mp hn; omega)]
    rfl
  have pure : (d-s+2)*b*(d-s-b+2) =
      2*(∑ n ∈ range (d-s+1), (n+1)*binaryHilbert G n) := by
    rw [← baselineEq, double_baseline_sum (by omega : 2*b ≤ d-s+2)]
    congr 1
    omega
  exact contradiction_of_formal_dominant_trace top s e family opened base openedBase kills
    domPositive domDistinct sumLe data domTop (fun i => outside_row_span_of_nonzero _ _ (directions i))
    surface F₀ surfaceFactors offSurface represents pure small budget

end

end KiwiLean.R402.DominantActualClosure
