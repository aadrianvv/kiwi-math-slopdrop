import KiwiLean.R033.SignedLaplaceFour

/-! Pair the own ordering with the reflected opposite ordering. The
frequency parameter J/R stays explicit until passage to the limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def terminalInputs (rev sg : Bool) (z : TerminalFour) : TerminalPair :=
  let v := (cutSign sg z.1,cutSign sg z.2)
  if rev then v.swap else v

theorem terminalInputs_cont (rev sg : Bool) : Continuous (terminalInputs rev sg) := by
  change Continuous (fun z => terminalInputs rev sg z)
  cases rev <;> cases sg <;> simp only [terminalInputs,cutSign,Bool.false_eq_true,ite_true,ite_false,
    Prod.swap_prod_mk] <;> fun_prop

theorem terminalInputs_preserving (P : ProbabilityMeasure ReverseHistory) (rev sg : Bool) :
    let Q := P.map (reverseSignedAt 0)
    MeasurePreserving (terminalInputs rev sg) (signedFourLaw P : Measure TerminalFour)
      (Q.prod Q : Measure TerminalPair) := by
  intro Q
  have p := cutSign_pres (Q : Measure C(ℝ,ℝ)) sg
  cases rev
  · exact p.prod p
  exact Measure.measurePreserving_swap.comp (p.prod p)

def terminalReflect (j : ℝ) (v : C(ℝ,ℝ)) : C(ℝ,ℝ) where
  toFun w := exp (-w*j) * v (-w)
  continuous_toFun := by fun_prop

def terminalJoined (j : ℝ) (rev sg : Bool) (z : TerminalFour) : C(ℝ,ℝ) :=
  let v := terminalInputs rev sg z
  v.1 + terminalReflect j v.2

theorem terminalReflect_cont : Continuous (fun x : ℝ × C(ℝ,ℝ) => terminalReflect x.1 x.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × C(ℝ,ℝ)) × ℝ => exp (-p.2*p.1.1) * p.1.2 (-p.2))
  fun_prop

theorem terminalJoined_cont (rev sg : Bool) :
    Continuous (fun p : ℝ × TerminalFour => terminalJoined p.1 rev sg p.2) := by
  have h := (terminalInputs_cont rev sg).comp (continuous_snd (X:=ℝ))
  exact h.fst.add (terminalReflect_cont.comp (continuous_fst.prodMk h.snd))

theorem terminalJoined_read (F : FBM.{0} (1/2)) (h : ℕ) (sg rev : Bool)
    (z : Fin 3 → DyadicWorld F) (J w : ℝ) :
    (rightReference F (z 0) h J sg rev w + rightReference F (z 1) h J sg (!rev) w) /
      sqrt ((h:ℝ)+2) = terminalJoined (J / ((h:ℝ)+2)) rev sg (signedTerminalFour F h z) w := by
  rw [add_div,signedTerminal_read,signedTerminal_read]
  have E : -(w / ((h:ℝ)+2))*J = -w*(J / ((h:ℝ)+2)) := by ring
  cases rev <;> cases sg <;> simp only [E,terminalJoined,terminalReflect,terminalInputs,cutSign,
    signedTerminalFour,signedTerminalPair,ContinuousMap.add_apply,ContinuousMap.coe_mk,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,Prod.swap_prod_mk] <;>
      exact add_comm ..

#print axioms terminalJoined_read
end KiwiLean.R033
