import KiwiLean.R033.InteriorClock
import KiwiLean.R033.InteriorMesh
import KiwiLean.R033.InteriorThreeRows
import KiwiLean.R033.MiddleReflection

/-! A single algebraic comparison window suffices outside the three
exceptional row events, simultaneously for both orderings and signs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

theorem interior_envelope (F : FBM (1/2)) {p D : ℝ} (pp : 1 < p) (dp : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ terminalCut n → Even n →
      ∀ z : Fin 3 → DyadicWorld F, (∀ u : Fin 3, ∀ i, fullPrimitiveMatch F (2^i) (z u i)) →
      z ∉ interiorBad F n p D →
      ∀ t ∈ Icc (log 2) (log (terminalScale n)), ∀ rev sg : Bool,
      shiftedKacRead (n+1) (orderedDegree F n rev z) (if sg then -1 else 1) t -
        (∑ i ∈ Finset.range (prefixCover (terminalCut n)),
          refPiece F (refOrdering F z rev) i (terminalScale n) sg t)
      ≤ C / (1 + min (t-log 2) (log (terminalScale n)-t))^p := by
  obtain ⟨A,an,price⟩ := interior_mesh pp
  let K := 2*sqrt 2*D
  have kn : 0 ≤ K := by unfold K; positivity
  refine ⟨K*A,mul_nonneg kn an,?_⟩
  intro n wh hn z hz good t ht rev sg
  let h := terminalCut n
  let R := terminalScale n
  have rows (s : Bool) : refOrdering F z s ∉ interiorRowBad F h p D := by
    intro e
    apply good
    cases s
    · exact Or.inl e
    exact Or.inr (Or.inl e)
  have both (s : Bool) (i : ℕ) (hi : i < prefixCover h) :
      interiorMark F h i (refOrdering F z s) ≤ D * transferLevel p (prefixCover h) i :=
    le_of_not_ge (fun e => rows s ⟨i,hi,e⟩)
  have middle : middleMark n R (centerOrdering F n z rev) ≤ D := by
    have m : middleMark n R (ordinaryPhysicalStream F (z 2)) ≤ D :=
      le_of_not_ge (fun e => good (Or.inr (Or.inr e)))
    cases rev
    · exact m
    simpa only [centerOrdering,ite_true,middleMark_reflection] using m
  have eq : orderedDegree F n rev z =
      (if rev then fun i => degreeAssembly F n z (n-i) else degreeAssembly F n z) := by
    cases rev <;> rfl
  rw [eq]
  refine (le_abs_self _).trans ((degreeAssembly_four_envelopes F hn z hz rev sg t).trans ?_)
  refine (interior_charge_bound F dp _ _ (both rev) (both (!rev)) middle t).trans ?_
  rw [mul_div_assoc K A]
  exact mul_le_mul_of_nonneg_left (price wh t ht) kn

#print axioms interior_envelope
end KiwiLean.R033
