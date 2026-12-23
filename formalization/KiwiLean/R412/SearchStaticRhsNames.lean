import KiwiLean.R412.RationalRows
/-! Symbolic rhs tags for the literal incumbent LP rows. No rational is
black-box-encoded: the executable branch reads only the vertex/edge tests
and its row occurrence name and dispatches a bounded arithmetic recipe. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Adaptive.Tests
inductive RHS where
  | zero | one | two | inv (j:ℕ) | mass (j:ℕ) | diam (i j:ℕ) | swing
  deriving DecidableEq
def RHS.read (K:ℚ) (scale:ℕ→ℚ) (den len:ℕ) : RHS→ℚ
  | .zero => 0 | .one => 1 | .two => 2 | .inv j => 1/(scale j)
  | .mass j => den*(10*K*scale j)-len | .diam i j=>den*(4*K*scale i/scale j)
  | .swing => den*(2*K)
variable {X I E L:Type} {n:E→ℕ} {N m:ℕ} [DecidableEq X] [DecidableEq I]
def metricName : MetricIndex X→RHS
  | .inl (.inr _) => .one | _ => .zero
def gaugeName (upper terminal:RHS) : GaugeRows I X→RHS
  | .inl (.inr _) => upper | .inr (.inr _) => terminal | _=>.zero
def levelName (G:X→X→Bool) (j:ℕ) : LevelRows I X→RHS
  | .inl a => metricName a | .inr (.inl p) => if G p.1 p.2 then .inv j else .zero
  | .inr (.inr (.inl _)) => .mass j | .inr (.inr (.inr a)) => gaugeName .one (.diam 0 j) a
def pastName (i j:ℕ) : EarlierRows I X→RHS
  | .inl a => metricName a | .inr (.inl _) => .zero | .inr (.inr a) => gaugeName .one (.diam i j) a
def orderName (G:X→X→Bool) (j:ℕ) : OrderIndex X→RHS
  | .inl a => metricName a | .inr (.inl p) => if G p.1 p.2 then .inv j else .zero | _=>.zero
def scalarName (G:X→X→Bool) (j:ℕ) : ScalarIndex X→RHS
  | .inr (.inr (.inr (.inr (.inr (.inr p))))) => if G p.1 p.2 then .inv j else .zero | _=>.zero
def axisName (G:X→X→Bool) (j:ℕ) {k:ℕ} : RulerRows X I k→RHS
  | .inl a=>orderName G j a | .inr (_, .inl a)=>scalarName G j a | .inr (_, .inr a)=>gaugeName .two .swing a
def rhsName (G:X→X→Bool) (pair:E→X→X→Bool) : RawMatrix.Rows X I L n N m→RHS
  | .inl (.inl _) => .two
  | .inl (.inr (.inl (j,a))) => levelName G j a
  | .inl (.inr (.inr (p,a))) => if p.2.1<p.1 then pastName p.2.1 p.1 a else .zero
  | .inr (j,.inl ⟨e,a⟩) => axisName (pair e) j a
  | .inr (_,.inr _) => .zero

private theorem guard_rhs_zero {q:Prop} [Decidable q] (p n:List (Fin m)) :
    (Tests.guard q ⟨p,n,0⟩).rhs=0 := by by_cases h:q <;> simp [Tests.guard,h]
private theorem edge_name (b:Bool) (j:ℕ) (K:ℚ) (s:ℕ→ℚ) (d l:ℕ) (P Q:List (Fin m)) :
    (Tests.guard (b=true) ⟨P,Q,1/(s j)⟩).rhs=(if b then RHS.inv j else RHS.zero).read K s d l := by
  cases b <;> rfl
omit [DecidableEq X] in
private theorem metric_name (f:X→X→Fin m) (a:MetricIndex X) (K:ℚ) (scale:ℕ→ℚ) (den len:ℕ) :
    (metric f a).rhs=(metricName a).read K scale den len := by
  rcases a with (a|a) | a | a | a <;> rfl
private theorem diameter_name (T:RawMatrix X I L E n) (f:X→X→Fin m) (u:I→Fin m) (i j:ℕ) (a:GaugeRows I X) :
    (T.diameter f u (4*T.K*T.scale i/T.scale j) a).rhs=(gaugeName .one (.diam i j) a).read T.K T.scale T.den T.labels.length := by
  rcases a with (a|a) | a | a
  · rfl
  · rfl
  · exact guard_rhs_zero ..
  · rfl
private theorem swing_name (T:RawMatrix X I L E n) (e:E) (v:X→Fin m) (u:I→Fin m) (a:GaugeRows I X) :
    (T.swing e v u a).rhs=(gaugeName .two .swing a).read T.K T.scale T.den T.labels.length := by
  rcases a with (a|a) | a | a
  · rfl
  · rfl
  · exact guard_rhs_zero ..
  · rfl

theorem rhs_of_test (T:RawMatrix X I L E n) (J:RawMatrix.Columns X I n N ↪ Fin m)
    (a:RawMatrix.Rows X I L n N m) :
    (T.tests J a).rhs=(rhsName T.graph T.paired a).read T.K T.scale T.den T.labels.length := by
  rcases a with (a | ⟨j,a⟩ | ⟨p,a⟩) | ⟨j,⟨e,a⟩|u⟩
  · rcases a with k|k <;> rfl
  · rcases a with a | p | x | g
    · exact metric_name .. 
    · exact edge_name ..
    · rfl
    · exact diameter_name ..
  · change ((if p.2.1<p.1 then _ else ⟨[],[],0⟩):SparseRow m).rhs =
      (if p.2.1<p.1 then pastName p.2.1 p.1 a else RHS.zero).read T.K T.scale T.den T.labels.length
    by_cases hi:p.2.1<p.1
    · simp only [hi,ite_true]
      rcases a with a | p | a
      · exact metric_name ..
      · rfl
      · exact diameter_name ..
    · simp only [hi,ite_false];rfl
  · rcases a with a|⟨v,a|a⟩
    · rcases a with a | p | p | p | p
      · exact metric_name ..
      · exact edge_name ..
      all_goals exact guard_rhs_zero ..
    · rcases a with x|x|x|x|x|x|p
      · rfl
      · rfl
      · exact guard_rhs_zero ..
      · exact guard_rhs_zero ..
      · rfl
      · exact guard_rhs_zero ..
      · exact edge_name ..
    · exact swing_name ..
  · exact guard_rhs_zero ..
#print axioms rhs_of_test
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
