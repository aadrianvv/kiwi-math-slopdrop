import KiwiLean.R402.DominantActualClosure
import KiwiLean.R402.FixedSurfaceBranchClosed
import KiwiLean.R402.SmallBinaryOrder

/-!
# R402: no first-half dip in a four-variable apolar algebra

A smaller-socle induction produces the actual square-zero chart
family. First-order reduction gives the unique least binary
equation. The fixed branch forces a dominant factor, and the
actual mixed-jet branch forbids it. The two named contradictions
therefore prove ordinary monotonicity to the midpoint.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KiwiLean.R402.ApolarUnimodalityClosedField

open scoped BigOperators
open MvPolynomial Module
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient R401.ColexRealizationShadow
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction
open SquareZeroRankBound SquareZeroSpan PolynomialOpenSpan R402.HyperplaneSequence ApolarPolar
open GenericBinaryOrder BinaryApolarProfile SmallBinaryOrder ChartJetFiltration AmbientJetRankBudget
open FixedSurfaceBranchClosed FixedEquationAnnihilator FixedSurfaceLineTrace RationalBinaryEquation SelectedFixedOrDominant
open DominantRootOpen DominantActualClosure

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

theorem first_half_adjacent_of_smaller {d i : ℕ} (top : H Vars K d →ₗ[K] K) (nonzero : top ≠ 0)
    (hi : 0 < i) (half : 2*i ≤ d) (smaller : SmallerSocleMonotone K d) :
    finrank K (quotientPiece (apolarIdeal top) (i-1)) ≤ finrank K (quotientPiece (apolarIdeal top) i) := by
  by_contra! dip
  let s := i-1
  have inside : s ≤ d := by dsimp only [s]; omega
  let _ : Module.Finite K (AlgebraOf top) := algebra_finite top
  let e := Module.finBasis K (AlgebraOf top)
  have polarSmall (strict : 2*i < d) (L : H Vars K 1) :
      finrank K (quotientPiece (apolarIdeal (polarTop top L)) (i-1)) ≤
        finrank K (quotientPiece (apolarIdeal (polarTop top L)) i) := by
    by_cases zero : polarTop top L = 0
    · rw [zero, zero_apolar_rank, zero_apolar_rank]
    · exact smaller (d' := d-1) (by omega) (polarTop top L) zero (i-1) i (by omega) (by omega)
  obtain ⟨q,P,qNe,selected,_,graded,squareZero,rankBound⟩ :=
    dip_gives_bounded_squareZero_chart_family hi half top nonzero dip polarSmall e
  have strictBudget : 2 * finrank K (chartSpan top e P q) < (d-s+3).choose 3 := by
    rw [show d-s+3 = d-i+4 by dsimp only [s]; omega]
    exact rankBound
  have kills (x : Chart → K) (hx : MvPolynomial.eval x q ≠ 0) (j : Fin 2) :
      evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0 :=
    LinearMap.mem_ker.mp ((selected x hx).2.2 j).2
  have nonzeroG (x : Chart → K) (hx : MvPolynomial.eval x q ≠ 0) :
      chartBinaryFamily top s e P x ≠ 0 :=
    binaryInverseForm_nonzero top x ⟨_,(selected x hx).2.1⟩
      (fun zero => (selected x hx).1 (congrArg Subtype.val zero)) (kills x hx)
  obtain ⟨prior,b,priorNe,positiveB,_,order⟩ :=
    chart_selection_has_generic_binary_order top nonzero s e P q qNe selected
  obtain ⟨base,baseOn⟩ : ∃ x : Chart → K, MvPolynomial.eval x prior ≠ 0 := by
    by_contra! nowhere
    exact priorNe (zero_of_vanish_on_principal_open prior 1 one_ne_zero (fun x _ => nowhere x))
  have small := small_order_from_chart_rank top inside e P q qNe base (order base baseOn).1
    (nonzeroG base (order base baseOn).1) graded kills strictBudget
  rw [(order base baseOn).2.1] at small
  have fits : b ≤ d-s := by omega
  have gradePrior (x : Chart → K) (hx : MvPolynomial.eval x prior ≠ 0) :
      evaluatedVector e P x ∈ grade top s := (selected x (order x hx).1).2.1
  have killsPrior (x : Chart → K) (hx : MvPolynomial.eval x prior ≠ 0) :
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0 := kills x (order x hx).1
  have sub : selectedSpan top e P prior ≤ chartSpan top e P q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.subset_span ⟨x,(order x hx).1,rfl⟩
  have squarePrior : selectedSpan top e P prior * selectedSpan top e P prior = ⊥ := by
    apply le_antisymm _ bot_le
    exact (mul_le_mul' sub sub).trans (le_of_eq squareZero)
  have eqLine (x : Chart → K) (hx : MvPolynomial.eval x prior ≠ 0) :
      finrank K (idealDegree (apolarIdeal (chartBinaryFamily top s e P x)) b) = 1 := by
    have fOrder := (order x hx).2.1
    have one := binary_minimal_equation_dimension_one (chartBinaryFamily top s e P x)
      (nonzeroG x (order x hx).1) (by rw [fOrder]; omega)
    rwa [fOrder] at one
  have earlier (x : Chart → K) (hx : MvPolynomial.eval x prior ≠ 0) {r : ℕ}
      (F : H (Fin 2) K r) (hr : r < b) (a : F.val ∈ apolarIdeal (chartBinaryFamily top s e P x)) :
      F.val = 0 := by
    let G := chartBinaryFamily top s e P x
    have fOrder : firstBinaryOrder G = b := (order x hx).2.1
    have full := binary_full_before_first G (fOrder.symm ▸ hr)
    have none : idealDegree (apolarIdeal G) r = ⊥ := by
      by_contra notBot
      have lt := (binary_ideal_ne_bot_iff G r).mp notBot
      omega
    have member : F ∈ idealDegree (apolarIdeal G) r := a
    rw [none, Submodule.mem_bot] at member
    exact congrArg Subtype.val member
  obtain ⟨R,opened,openedNe,pNe,onOpen,dominant⟩ :=
    original_chart_has_dominant_factor top e P prior priorNe (by dsimp only [s]; omega)
      gradePrior killsPrior squarePrior positiveB fits small eqLine (fun x hx {_} F hr a => earlier x hx F hr a)
      smaller
  let p := selectedPolynomial R
  have equation (x : Chart → K) (hx : MvPolynomial.eval x opened ≠ 0) :
      ∃ Q : H (Fin 2) K b, Q.val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e P x)) ∧
        dehom Q.val = p.map (MvPolynomial.eval x) := by
    let Q := equationAt b R x
    have member : Q ∈ K ∙ Q := Submodule.subset_span (Set.mem_singleton Q)
    have line := (onOpen x hx).2.2
    change K ∙ Q = _ at line
    rw [line] at member
    exact ⟨Q,member,(selectedPolynomial_specialize R x).symm⟩
  have rangeBound : 2 * finrank K (ambientTracePolynomial top s e P).range < (d-s+3).choose 3 := by
    rw [ambient_trace_range_finrank top inside e P q qNe graded]
    exact strictBudget
  exact contradiction_of_actual_dominant_factor top s b e P opened openedNe
    (fun x hx => killsPrior x (onOpen x hx).1) p pNe (selectedPolynomial_degree_le R) equation
    (fun x hx => ⟨nonzeroG x (order x (onOpen x hx).1).1,(order x (onOpen x hx).1).2.1⟩)
    positiveB small rangeBound dominant

/-- Unconditional ordinary first-half monotonicity after strong
induction on the actual socle degree. -/
theorem first_half_monotone (d : ℕ) (top : H Vars K d →ₗ[K] K) (nonzero : top ≠ 0)
    (i j : ℕ) (ij : i ≤ j) (half : 2*j ≤ d) :
    finrank K (quotientPiece (apolarIdeal top) i) ≤ finrank K (quotientPiece (apolarIdeal top) j) := by
  revert top nonzero i j ij half
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro top nonzero i j ij half
    have smaller : SmallerSocleMonotone K d :=
      fun {_} less f nf a b ab hb => ih _ less f nf a b ab hb
    revert i ij half
    induction j with
    | zero =>
      intro i ij _
      have eq : i = 0 := by omega
      subst i
      exact le_rfl
    | succ j previous =>
      intro i ij half
      by_cases eq : i = j+1
      · subst i
        exact le_rfl
      · exact (previous i (by omega) (by omega)).trans
          (first_half_adjacent_of_smaller top nonzero (i := j+1) (by omega) half smaller)

/-- Explicit ordinary unimodality, including the reflected second
half and the two equal central entries when the socle is odd. -/
theorem apolar_hilbert_unimodal (d : ℕ) (top : H Vars K d →ₗ[K] K) (nonzero : top ≠ 0) :
    (∀ i j, i ≤ j → 2*j ≤ d →
      finrank K (quotientPiece (apolarIdeal top) i) ≤ finrank K (quotientPiece (apolarIdeal top) j)) ∧
    (∀ i j, i ≤ j → j ≤ d → d ≤ 2*i →
      finrank K (quotientPiece (apolarIdeal top) j) ≤ finrank K (quotientPiece (apolarIdeal top) i)) := by
  refine ⟨first_half_monotone d top nonzero,?_⟩
  intro i j ij jd half
  have lo := first_half_monotone d top nonzero (d-j) (d-i) (by omega) (by omega)
  have sym (k : ℕ) (within : k ≤ d) :
      finrank K (quotientPiece (apolarIdeal top) (d-k)) = finrank K (quotientPiece (apolarIdeal top) k) := by
    simpa only [grade_finrank] using grade_symmetry top within
  rwa [sym j jd,sym i (ij.trans jd)] at lo

end

end KiwiLean.R402.ApolarUnimodalityClosedField
