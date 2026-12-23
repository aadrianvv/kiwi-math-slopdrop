import KiwiLean.R404.Dec23GPSProductLayers
import KiwiLean.R404.Dec23GPSLocalActivation

/-! Exact independence on disjoint finite site sets for the *two-field*
environment (critical state, allowed activations). This is the independent
annuli step in the GPS marked four-arm recurrence, not independence of
two concentric four-arm events sharing sites. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

abbrev PairEvent := Set (Config×Config)
def twoReads (S : Set Site) (E : PairEvent) : Prop :=
  ∀u v : Config×Config,EqOn u.1 v.1 S → EqOn u.2 v.2 S → (u∈E ↔ v∈E)

def fibers (S : Set Site) (x : S→Bool×Bool) : Config×Config :=
  ((fun z => if h : z∈S then (x ⟨z,h⟩).1 else false),
   (fun z => if h : z∈S then (x ⟨z,h⟩).2 else false))

def pack (p : Config×Config) : Site→Bool×Bool := fun z => (p.1 z,p.2 z)
def view (S : Set Site) (a : Site→Bool×Bool) : S→Bool×Bool := fun j=>a j.val

theorem read_event {E : PairEvent} {S : Set Site} (h : twoReads S E) :
    E=pack ⁻¹' (view S ⁻¹' (fibers S ⁻¹' E)) := by
  ext p
  apply h
  · intro j hj;simp only [fibers,view,pack,dite_eq_left hj]
  · intro j hj;simp only [fibers,view,pack,dite_eq_left hj]

theorem twoReads_inter {S T : Set Site} {E F : PairEvent} (s : twoReads S E) (t : twoReads T F) :
    twoReads (S∪T) (E∩F) := by
  intro u v c b
  exact and_congr (s _ _ (c.mono subset_union_left) (b.mono subset_union_left))
    (t _ _ (c.mono subset_union_right) (b.mono subset_union_right))

theorem disjoint_pair_price (p q : Bias) {S T : Set Site} (sfin : S.Finite) (tfin : T.Finite)
    (dis : Disjoint S T) {E F : PairEvent} (s : twoReads S E) (t : twoReads T F) :
    ((siteLaw p).prod (siteLaw q)).real (E∩F)=((siteLaw p).prod (siteLaw q)).real E*((siteLaw p).prod (siteLaw q)).real F := by
  let : Fintype S := sfin.fintype
  let : Fintype T := tfin.fintype
  let μ:=(siteLaw p).prod (siteLaw q)
  let ν:=Measure.infinitePi (fun _ : Site => (bernoulliMeasure true false p).prod (bernoulliMeasure true false q))
  have Z : MeasurePreserving pack μ ν := GPSLayers.zip (fun _ : Site=>bernoulliMeasure true false p) (fun _ : Site=>bernoulliMeasure true false q)
  have st (B : Set (Site→Bool×Bool)) (b : MeasurableSet B) : μ.real (pack ⁻¹' B)=ν.real B := by
    rw [←map_measureReal_apply Z.measurable b,Z.map_eq]
  let A:=fibers S ⁻¹' E
  let B:=fibers T ⁻¹' F
  have ma : MeasurableSet A:=(Set.to_countable _).measurableSet
  have mb : MeasurableSet B:=(Set.to_countable _).measurableSet
  have vs (L : Set Site) : Measurable (view L) := Measurable.of_eval (fun j => measurable_pi_apply j.val)
  have ind : iIndepFun (fun j (a:Site→Bool×Bool) => a j) ν :=
    iIndepFun_infinitePi (P:=fun _ : Site=>(bernoulliMeasure true false p).prod (bernoulliMeasure true false q)) (X:=fun _=>id) (fun _=>measurable_id)
  have law:= (ind.indepFun_set S T dis (fun j=>measurable_pi_apply j)).measure_inter_preimage_eq_mul A B ma mb
  change μ.real (E∩F)=μ.real E*μ.real F
  rw [read_event s,read_event t]
  change μ.real ((pack ⁻¹' (view S ⁻¹' A))∩(pack ⁻¹' (view T ⁻¹' B)))=_
  rw [←preimage_inter,st _ (((vs S) ma).inter ((vs T) mb)),st _ ((vs S) ma),st _ ((vs T) mb)]
  change ν (view S ⁻¹' A ∩ view T ⁻¹' B)=ν (view S ⁻¹' A)*ν (view T ⁻¹' B) at law
  exact (congrArg ENNReal.toReal law).trans ENNReal.toReal_mul

theorem three_zone_price (p q : Bias) {A B C : PairEvent} {I J K : Set Site}
    (i : I.Finite) (j : J.Finite) (k : K.Finite) (ij : Disjoint I J) (ik : Disjoint I K) (jk : Disjoint J K)
    (a : twoReads I A) (b : twoReads J B) (c : twoReads K C) :
    let P:=((siteLaw p).prod (siteLaw q)).real
    P ((A∩B)∩C)=P A*P B*P C := by
  change ((siteLaw p).prod (siteLaw q)).real _=_
  rw [disjoint_pair_price p q (i.union j) k (disjoint_union_left.mpr ⟨ik,jk⟩) (twoReads_inter a b) c,
    disjoint_pair_price p q i j ij a b]
#print axioms three_zone_price
end KiwiLean.R404.Triangular.GPSLocal
