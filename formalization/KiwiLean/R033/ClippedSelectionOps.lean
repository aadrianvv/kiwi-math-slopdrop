import KiwiLean.R033.SelectedSumDifference
import KiwiLean.R033.ClippedNoiseChain
import KiwiLean.R033.DyadSelectionOps
/-! Change any selected blocks, including the partially retained final block,
on the very same full Brownian paths as the raw coefficient coupling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem clipped_selection_change {Y:Type} (F:FBM.{0} (1/2)){n:ℕ}(p:Fin n→Prop)[DecidablePred p]
    {q b:ℝ}(pos:0<q)(bp:0<b)(U:Fin n→Y→F.Ω)(x:Subtype p→Y)(z u:{i//¬p i}→Y)(t:ℝ):
    (∑i:Fin n,(clippedDyadWindow F pos bp i.val).X t (U i (fillSelection p x u i)))-
     (∑i:Fin n,(clippedDyadWindow F pos bp i.val).X t (U i (fillSelection p x z i)))≤
       (∑i:{j//¬p j},(liteWeightedHeight (q:=q) F i.val.val (U i.val (z i))+
                            liteWeightedHeight (q:=q) F i.val.val (U i.val (u i)))*
                               exp (-(1/2:ℝ)*|t-log (liteStart q i.val.val)|)):=by
  let f:=fun (v:{j//¬p j}→Y)(i:Fin n)=>(clippedDyadWindow F pos bp i.val).X t (U i (fillSelection p x v i))
  refine selected_sum_difference p (f u) (f z) (fun i=>(liteWeightedHeight (q:=q) F i.val.val (U i.val (z i))+liteWeightedHeight (q:=q) F i.val.val (U i.val (u i)))*exp (-(1/2:ℝ)*|t-log (liteStart q i.val.val)|)) ?_ ?_
  · intro i; simp only [f,fillSelection,dite_eq_left i.property]
  · intro i
    simp only [f,fillSelection,dite_eq_right i.property]
    apply two_bounds_difference
    · exact clipped_dyad_profile F pos bp i.val.val (U i.val (u i)) t
    · exact clipped_dyad_profile F pos bp i.val.val (U i.val (z i)) t
#print axioms clipped_selection_change
end KiwiLean.R033
