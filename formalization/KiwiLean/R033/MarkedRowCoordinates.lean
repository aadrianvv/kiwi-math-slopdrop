import KiwiLean.R033.PhysicalNoiseCoordinates
import KiwiLean.R033.PairedSparseDom
/-! An arbitrary set of full marked rows can be preserved while all the
unselected rows, and the extra terminal sample, are read as two independent
Brownian channel arrays. Independence is imposed only on original rows,
never after conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Finset

theorem swap_middle_four {A B C D:Type}[MeasurableSpace A][MeasurableSpace B][MeasurableSpace C][MeasurableSpace D]
    (a:Measure A)(b:Measure B)(c:Measure C)(d:Measure D)
    [IsProbabilityMeasure a][IsProbabilityMeasure b][IsProbabilityMeasure c][IsProbabilityMeasure d]:
    MeasurePreserving (fun z:(A×B)×(C×D)=>((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)):=by
  have H:MeasurePreserving (fun z:B×(C×D)=>(z.2.1,(z.1,z.2.2)))
      (b.prod (c.prod d)) (c.prod (b.prod d)):=
    (measurePreserving_prodAssoc c b d).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id d)).comp ((measurePreserving_prodAssoc b c d).symm _))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm _).comp
    (((MeasurePreserving.id a).prod H).comp (measurePreserving_prodAssoc a b (c.prod d)))

def markedRowCoordinates {Y X:Type}{n:ℕ}(p:Fin n→Prop)[DecidablePred p]
    (e:ℕ→Y→X×X)(z:Fin (n+1)→Y):
    ({i//¬p i}→Y)×(((Subtype p→X)×X)×((Subtype p→X)×X)):=
  (fun i=>z i.val.castSucc,
   ((fun i=> (e i.val.val (z i.val.castSucc)).1),(e n (z (Fin.last n))).1),
   ((fun i=> (e i.val.val (z i.val.castSucc)).2),(e n (z (Fin.last n))).2))

theorem marked_row_coordinates_law {Y X:Type}[MeasurableSpace Y][MeasurableSpace X]
    (W:Measure Y)[IsProbabilityMeasure W](μ:Measure X)[IsProbabilityMeasure μ]
    (e:ℕ→Y→X×X)(noise:∀i,MeasurePreserving (e i) W (μ.prod μ)){n:ℕ}(p:Fin n→Prop)[DecidablePred p]:
    let V:=Measure.pi fun _:{i//¬p i}=>W
    let L:=(Measure.pi (fun _:Subtype p=>μ)).prod μ
    MeasurePreserving (markedRowCoordinates p e) (Measure.pi (fun _:Fin (n+1)=>W)) (V.prod (L.prod L)):=by
  let V:=Measure.pi fun _:{i//¬p i}=>W
  let U:=Measure.pi fun _:Subtype p=>W
  let K:=Measure.pi fun _:Subtype p=>μ
  have S:MeasurePreserving (fun z:Fin n→Y=>((fun i:{j//¬p j}=>z i.val),fun i:Subtype p=>z i.val))
      (Measure.pi (fun _:Fin n=>W)) (V.prod U):=
    Measure.measurePreserving_swap.comp (measurePreserving_piEquivPiSubtypeProd (fun _:Fin n=>W) p)
  have T:=((measurePreserving_prodAssoc V U W).comp ((S.prod (MeasurePreserving.id W)).comp (reserveLast_law W n)))
  have P:=pairedReads_law (fun _:Subtype p=>W) (fun _:Subtype p=>μ) (fun i=>e i.val.val) (fun i=>noise i.val.val)
  have D:MeasurePreserving (fun z:(Subtype p→Y)×Y=>
    (((fun i:Subtype p=>(e i.val.val (z.1 i)).1),(e n z.2).1),((fun i:Subtype p=>(e i.val.val (z.1 i)).2),(e n z.2).2)))
      (U.prod W) ((K.prod μ).prod (K.prod μ)):=(swap_middle_four K K μ μ).comp (P.prod (noise n))
  exact ((MeasurePreserving.id V).prod D).comp T
#print axioms marked_row_coordinates_law
end KiwiLean.R033
