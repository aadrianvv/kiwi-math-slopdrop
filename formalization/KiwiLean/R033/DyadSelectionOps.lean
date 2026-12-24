import KiwiLean.R033.DyadPathCore
import KiwiLean.R033.WindowChainInput
import KiwiLean.R033.SectionInput
/-! The Gaussian section price charges only the chosen blocks, even when
their indices have holes. Unselected noises, both before and after each
selected block, are still integrated with their original probability law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def fillSelection {ι Y:Type}(p:ι→Prop)[DecidablePred p]
    (x:Subtype p→Y)(u:{i//¬p i}→Y)(i:ι):Y:=if h:p i then x ⟨i,h⟩ else u ⟨i,h⟩
theorem fillSelection_law {ι Y:Type}[Fintype ι][MeasurableSpace Y]
    (p:ι→Prop)[DecidablePred p](ν:ι→Measure Y)[∀i,IsProbabilityMeasure (ν i)]:
    MeasurePreserving (fun z:(Subtype p→Y)×({i//¬p i}→Y)=>fillSelection p z.1 z.2)
       ((Measure.pi (fun i:Subtype p=>ν i.val)).prod (Measure.pi (fun i:{j//¬p j}=>ν i.val)))
       (Measure.pi ν):=(measurePreserving_piEquivPiSubtypeProd ν p).symm _

theorem dyad_selection_change {Y:Type} (F:FBM.{0} (1/2)){n:ℕ}(p:Fin n→Prop)[DecidablePred p]
    {q:ℝ}(pos:0<q)(U:Fin n→Y→F.Ω)(x:Subtype p→Y)(z u:{i//¬p i}→Y)(t:ℝ):
    (∑i:Fin n,(liteNoise F pos i.val).X t (U i (fillSelection p x u i)))-
     (∑i:Fin n,(liteNoise F pos i.val).X t (U i (fillSelection p x z i)))≤
       (∑i:{j//¬p j},(liteWeightedHeight (q:=q) F i.val.val (U i.val (z i))+
                            liteWeightedHeight (q:=q) F i.val.val (U i.val (u i)))*
                               exp (-(1/2:ℝ)*|t-log (liteStart q i.val.val)|)):=by
  classical
  let a:=fun (v:{j//¬p j}→Y)(i:Fin n)=>(liteNoise F pos i.val).X t (U i (fillSelection p x v i))
  change (∑i,a u i)-(∑i,a z i)≤_
  rw [←Fintype.sum_subtype_add_sum_subtype p (a u),←Fintype.sum_subtype_add_sum_subtype p (a z)]
  have same(i:Subtype p):a u i.val=a z i.val:=by simp [a,fillSelection,i.property]
  simp_rw [same]
  rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have ru:=liteFieldProfile F pos i.val.val (U i.val (u i)) t
  have rz:=liteFieldProfile F pos i.val.val (U i.val (z i)) t
  simp only [a,fillSelection,dite_eq_right i.property]
  nlinarith only [ru,rz,le_abs_self ((liteNoise F pos i.val.val).X t (U i.val (u i))),
                    neg_le_abs ((liteNoise F pos i.val.val).X t (U i.val (z i)))]


#print axioms dyad_selection_change
end KiwiLean.R033
