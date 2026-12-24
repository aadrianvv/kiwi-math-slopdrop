import KiwiLean.R402.SquareZeroRankBound
import KiwiLean.R402.GenericBinaryOrder
import KiwiLean.R402.AmbientJetRankBudget
import KiwiLean.R402.PureTransverseRank
import KiwiLean.R402.BaselineJetNumerics

/-!
# The actual R402 reduction to the small binary-order range

The rank of the actual chart trace is exactly dim E and bounds the
sum of its genuine directional jet layers. At every binary degree,
the transverse tests already force (n+1)hₙᵇⁱⁿ independent vectors.
The exact profile and trapezoid sum therefore contradict the strict
upper budget for b≥(k+2)/4. The first binary apolar equation is
consequently unique up to scalar on the chosen chart open.
-/

namespace KiwiLean.R402.SmallBinaryOrder

open scoped BigOperators
open Module MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient R401.GenericRankOpen
open R402.ApolarChartFamily R402.ApolarPolar R402.GrassmannianSquareZero
open R402.PolynomialOpenSpan R402.SquareZeroSpan R402.HyperplaneSequence
open R402.GraphBinaryRestriction R402.BinaryApolarProfile R402.GenericBinaryOrder
open R402.NormalizedHilbert R402.ChartJetFiltration R402.AmbientJetRankBudget
open R402.PureTransverseRank R402.BaselineJetNumerics R402.SquareZeroRankBound

noncomputable section

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*} [Fintype ι]

/-- The actual section (2)--(6) comparison, with the real chart open
and genuine quotient trace. -/
theorem small_order_from_chart_rank [Infinite K] [CharZero K]
    (top : H Vars K d →ₗ[K] K) {s : ℕ} (inside : s≤d)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (q : MvPolynomial Chart K) (qNe : q≠0) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ q ≠ 0)
    (nonzero : chartBinaryFamily top s e P A₀ ≠ 0)
    (inGrade : chartSpan top e P q ≤ grade top s)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    (strictBudget : 2*finrank K (chartSpan top e P q) < (d-s+3).choose 3) :
    4*firstBinaryOrder (chartBinaryFamily top s e P A₀) < d-s+2 := by
  let F := chartBinaryFamily top s e P A₀
  let b := firstBinaryOrder F
  let k := d-s
  have shape := binary_first_order_profile F nonzero
  have cutoff : 2*b≤k+2 := shape.2.1
  have baseline : baselineSum k b ≤ finrank K (chartSpan top e P q) := by
    apply le_trans ?_ (jet_sum_le_span_rank top inside e P q qNe inGrade A₀ (k+1))
    unfold baselineSum
    apply Finset.sum_le_sum
    intro n hn
    have atDegree : n≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have realProfile := shape.2.2.2.2 n atDegree
    change (n+1)*profile k b n ≤ _
    rw [show profile k b n = binaryHilbert F n from realProfile.symm]
    exact pure_transverse_rank top s e P q A₀ baseOnOpen kills atDegree
      (fun r positive _ => Nat.cast_ne_zero.mpr positive.ne')
  exact order_lt_quarter_of_strict_budget cutoff baseline strictBudget

/-- At a binary order below the middle seam, the first apolar
equation spans a one-dimensional actual ideal piece. -/
theorem binary_minimal_equation_dimension_one {k : ℕ}
    (F : H (Fin 2) K k →ₗ[K] K) (nonzero : F≠0)
    (small : 2*firstBinaryOrder F < k+2) :
    finrank K (idealDegree (apolarIdeal F) (firstBinaryOrder F)) = 1 := by
  let b := firstBinaryOrder F
  have shape := binary_first_order_profile F nonzero
  have positive : 0 < b := shape.1
  have within : b≤k := by change 2*b<k+2 at small; omega
  have middle : b≤k-b+1 := by change 2*b<k+2 at small; omega
  have entry := shape.2.2.2.2 b within
  change binaryHilbert F b = min (b+1) (min b (k-b+1)) at entry
  rw [min_eq_left middle,min_eq_right (by omega : b≤b+1)] at entry
  let _ : FiniteDimensional K (H (Fin 2) K b) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K b)
  have rank := Submodule.finrank_quotient_add_finrank (idealDegree (apolarIdeal F) b)
  change binaryHilbert F b + finrank K (idealDegree (apolarIdeal F) b) =
    finrank K (H (Fin 2) K b) at rank
  rw [entry,homogeneous_finrank 1 K b,Nat.choose_one_right] at rank
  change finrank K (idealDegree (apolarIdeal F) b) = 1
  omega

/-- Actual minimal-dip reduction to the remaining small b case. The
old open still defines E; the smaller open only makes the first binary
order constant and the first equation a line. The smaller-socle
hypothesis is the paper's explicit minimality input. -/
theorem dip_forces_small_binary_order [Infinite K] [CharZero K] {i : ℕ}
    (hi : 0 < i) (half : 2*i≤d)
    (top : H Vars K d →ₗ[K] K) (topNonzero : top≠0)
    (dip : finrank K (quotientPiece (apolarIdeal top) i) <
      finrank K (quotientPiece (apolarIdeal top) (i-1)))
    (smaller_socle : 2*i<d → ∀ L : H Vars K 1,
      finrank K (quotientPiece (apolarIdeal (polarTop top L)) (i-1)) ≤
      finrank K (quotientPiece (apolarIdeal (polarTop top L)) i))
    (e : Basis ι K (AlgebraOf top)) :
    ∃ (q q' : MvPolynomial Chart K) (P : ι → MvPolynomial Chart K) (b : ℕ),
      q≠0 ∧ q'≠0 ∧ 0<b ∧ 4*b<d-i+3 ∧
      let E := chartSpan top e P q
      E≠⊥ ∧ E≤grade top (i-1) ∧ E*E=⊥ ∧
        ∀ x : Chart → K, MvPolynomial.eval x q' ≠ 0 →
          MvPolynomial.eval x q ≠ 0 ∧ firstBinaryOrder (chartBinaryFamily top (i-1) e P x) = b ∧
          finrank K (idealDegree (apolarIdeal (chartBinaryFamily top (i-1) e P x)) b) = 1 := by
  obtain ⟨q,P,qNe,selected,ENe,EGrade,squareZero,strict⟩ :=
    dip_gives_bounded_squareZero_chart_family hi half top topNonzero dip smaller_socle e
  let s := i-1
  obtain ⟨q',b,q'Ne,bPos,_,sameOrder⟩ :=
    chart_selection_has_generic_binary_order top topNonzero s e P q qNe selected
  have kills (x : Chart → K) (hx : MvPolynomial.eval x q ≠ 0) (j : Fin 2) :
      evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0 :=
    LinearMap.mem_ker.mp ((selected x hx).2.2 j).2
  have nonzero (x : Chart → K) (hx : MvPolynomial.eval x q ≠ 0) :
      chartBinaryFamily top s e P x ≠ 0 :=
    binaryInverseForm_nonzero top x ⟨_,(selected x hx).2.1⟩
      (fun zero => (selected x hx).1 (congrArg Subtype.val zero)) (kills x hx)
  have actualBudget : 2*finrank K (chartSpan top e P q) < (d-s+3).choose 3 := by
    rw [show d-s+3=d-i+4 by dsimp [s]; omega]
    exact strict
  have occupied : ∃ A₀ : Chart → K, MvPolynomial.eval A₀ q' ≠ 0 := by
    by_contra! none
    exact q'Ne (zero_of_all_evaluations q' none)
  obtain ⟨A₀,baseOnNew⟩ := occupied
  obtain ⟨baseOnOpen,baseOrder,_⟩ := sameOrder A₀ baseOnNew
  have order := small_order_from_chart_rank top (s:=s) (by dsimp [s]; omega) e P q qNe A₀
    baseOnOpen (nonzero A₀ baseOnOpen) EGrade kills actualBudget
  rw [baseOrder] at order
  have small : 4*b<d-i+3 := by simpa only [show d-s+2=d-i+3 by dsimp [s]; omega] using order
  refine ⟨q,q',P,b,qNe,q'Ne,bPos,small,ENe,EGrade,squareZero,?_⟩
  intro x hx
  obtain ⟨old,first,_⟩ := sameOrder x hx
  refine ⟨old,first,?_⟩
  have unique := binary_minimal_equation_dimension_one (chartBinaryFamily top s e P x)
    (nonzero x old) (by rw [first]; omega)
  rwa [first] at unique

end

end KiwiLean.R402.SmallBinaryOrder
