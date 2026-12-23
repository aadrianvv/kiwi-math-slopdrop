import KiwiLean.R412.SearchNumberedTrial
import KiwiLean.R412.SearchSheetPermutationAligned
import KiwiLean.R412.ForestAligned

/-! A successful *printed* random-clock run produces an actual canonical
`Scheme.Trial` for the SAME rational coordinates, tower, final joint metric
and all decoded directional chains. No permutation invariance of a chosen
LP optimizer, covariance of its random tape, or new schedule is assumed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock
variable {X J I B L E : Type*} [Fintype L] [Fintype X] [DecidableEq X] [Fintype E] [Fintype J]
  [Fintype I] [Nonempty I] [DecidableEq L] (R : Scheme X J I B L E)
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m)

/-- The bijection underlying the actual canonical numbering, not an arbitrary
ordering chosen anew for the accepted output. -/
def trialIndices : R.sheet.Columns ≃ Fin R.sheet.size := Fintype.equivFinOfCardEq R.sheet.columns_card

/-- Keep the measured joint metric D, the full history W, and the same
point entries after relabelling; precision here is the one proved by the real
solver in its own numbering. -/
def Trial.ofNumbered (y : Point m) (C : Clock X (J×I×X) R.M R.N m) (W : History X R.M)
    (O : R.sheet.Aligned Jc.toEmbedding R.aux R.b y C)
    (hy : (R.sheet.matrix Jc.toEmbedding).feasible y)
    (hp : Precision y (solutionBits m (Fintype.card (R.sheet.Rows (m:=m))) (Tests.blockBits R.enc)
      (cutBound R.N (Fintype.card X))))
    (hc : C.Complete W) (h0 : W.previous 0=Clock.initial X) (hW : C.Passing W)
    (D : PseudoMetricSpace X) (hj : R.plan.Joint O.vector R.b (C.delta W R.N) D) : R.Trial := by
  let K := R.trialIndices
  have hm : m=R.sheet.size := ((Fintype.card_congr Jc).trans (Fintype.card_fin m)).symm.trans R.sheet.columns_card
  have prec := R.sheet.move_precision Jc K y hp
  rw [R.sheet.rows_card] at prec
  refine ⟨R.sheet.movePoint Jc K y,W,R.sheet.move_feasible Jc K y hy,?_,O.movedClock Jc K,
    O.move Jc K hy,C.readdress_complete _ _ _ W hc,?_,C.readdress_passing _ _ _ W hW,D,
    O.moved_joint Jc K hy hj⟩
  · convert prec using 2 <;> rw [hm]
  · intro a b;rw [h0];rfl

/-- An extensional public certificate accompanying the canonical trial. It
retains every named input-coordinate value, not just the value of its LP
objective, and the same actual metric and lane clocks. -/
structure Trial.Reflects (Q : R.Trial) (y : Point m) (C : Clock X (J×I×X) R.M R.N m)
    (W : History X R.M) (O : R.sheet.Aligned Jc.toEmbedding R.aux R.b y C)
    (D : PseudoMetricSpace X) : Prop where
  values : ∀p : R.sheet.Columns,Q.y (R.sheet.indices p)=y (Jc p)
  history : Q.W=W
  finalMetric : Q.D=D
  clocks : ∀ h,Q.C.delta Q.W h=C.delta W h
  chains : ∀ j e,Q.O.chain j e=O.chain j e
  vector : Q.O.vector=O.vector

/-- `ofNumbered` preserves its inputs with all actual component equalities. -/
theorem Trial.reflects_ofNumbered (y : Point m) (C : Clock X (J×I×X) R.M R.N m) (W : History X R.M)
    (O : R.sheet.Aligned Jc.toEmbedding R.aux R.b y C)
    (hy : (R.sheet.matrix Jc.toEmbedding).feasible y)
    (hp : Precision y (solutionBits m (Fintype.card (R.sheet.Rows (m:=m))) (Tests.blockBits R.enc)
      (cutBound R.N (Fintype.card X))))
    (hc : C.Complete W) (h0 : W.previous 0=Clock.initial X) (hW : C.Passing W)
    (D : PseudoMetricSpace X) (hj : R.plan.Joint O.vector R.b (C.delta W R.N) D) :
    (Trial.ofNumbered R Jc y C W O hy hp hc h0 hW D hj).Reflects R Jc y C W O D :=
  ⟨R.sheet.move_read Jc R.trialIndices y,rfl,rfl,O.moved_delta Jc R.trialIndices W,
    O.moved_chain Jc R.trialIndices hy,O.moved_vector Jc R.trialIndices hy⟩

end KiwiLean.R412.Routing.Scheme

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock
variable {X J I B L E : Type} [Fintype L] [Fintype X] [DecidableEq X] [Fintype E] [Fintype J]
  [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {m : ℕ} (Jc : R.sheet.Columns ≃ Fin m) {Y : Type*} [MetricSpace Y]
  {F : Interpolation R.graph Y} {T : Host Y E} [MeasurableSpace Y] [BorelSpace Y]
  [DecidableEq (R.sheet.Rows (m := m))]

/-- Universal in the tape and actual output, not merely an existential
proposal after seeing one good random tape. The numeric array read by the
canonical downstream geometry is exactly the printed one. -/
theorem listed_canonical_trial (H : R.LocalTests) (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X)
    (xs : List X) (all : ∀ x,x∈xs) (rows : List (R.sheet.Rows (m:=m))) (hr : ∀ i,i∈rows) :
    let S := R.sheet
    let P := S.matrix Jc.toEmbedding
    let Q := (R.listedTables Jc xs).kit R.M
    let B := Tests.blockBits R.enc
    let A := cutBound R.N (Fintype.card X)
    let ts := RandomClock.attempts (Fintype.card X) R.M R.N m
    ∀ (u : RandomClock.Tape X R.M R.N m ts) (s : Progress (Tower X R.M) m),
      RandomClock.solve P rows B (S.coor Jc.toEmbedding) xs Q x (Program.pos R x) ts u=some s →
      s.charge≤lpInspections m (Fintype.card (S.Rows (m:=m))) rows.length B A ∧
      ∃ (T : R.Trial) (C : Clock X (J×I×X) R.M R.N m) (W : History X R.M)
        (O : S.Aligned Jc.toEmbedding R.aux R.b s.x C),
        T.Reflects R Jc s.x C W O T.D ∧ s.found=some T.W.tower ∧ T.W.tower.SelfNamed ∧
        W.previous 0=Clock.initial X ∧ C.Complete W ∧ C.Passing W ∧ R.plan.Joint O.vector R.b (C.delta W R.N) T.D := by
  intro S P Q B A ts u s eq
  obtain ⟨hy,hp,charge,C,W,O,hc,pass,h0,found,self⟩:=R.listed_history Jc H G U x xs all rows hr u s eq
  obtain ⟨D,hj⟩:=O.final_choice R.plan H.paths W
  let Z := Trial.ofNumbered R Jc s.x C W O hy hp hc h0 pass D hj
  have data := Trial.reflects_ofNumbered R Jc s.x C W O hy hp hc h0 pass D hj
  exact ⟨charge,Z,C,W,O,data,found,self,h0,hc,pass,hj⟩

#print axioms Trial.ofNumbered
#print axioms Trial.reflects_ofNumbered
#print axioms listed_canonical_trial
end KiwiLean.R412.Routing.Scheme
