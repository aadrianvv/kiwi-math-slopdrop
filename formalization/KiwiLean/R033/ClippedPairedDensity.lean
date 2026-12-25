import KiwiLean.R033.ClippedOneDensity
import KiwiLean.R033.PairedSparseDom
/-! Genuine common-mark joint Gaussian estimate needed for the original
two-sign Kac path, as opposed to a bound on either marginal separately. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem physical_paired_density {Y:Type}[MeasurableSpace Y]
    (F:FBM.{0} (1/2))(chain:WindowChainInput)(W:ℝ→F.Ω→ℝ)(h0:∀a,0<a→∀w,0≤W a w)(dom:ClippedOneDom F W)
    {q b:ℝ}(pos:0<q)(bp:0<b)(cap:2*q≤b)(n:ℕ)(R:PathLaw (windowKernel (cutDyad q b n) b))
    (p:Fin n→Prop)[DecidablePred p](S:Set ℝ)(ne:S.Nonempty)(range:∀x∈S,q≤exp x ∧ exp x≤b)
    (k h:ℝ→ℝ)(ck:Continuous k)(ch:Continuous h)(hk:∀x∈S,0≤k x)(hh:∀x∈S,0≤h x)
    (ν:{i//¬p i}→Measure Y)[∀i,IsProbabilityMeasure (ν i)]
    (u:{i//¬p i}→Y→F.Ω×F.Ω)(hu:∀i,MeasurePreserving (u i) (ν i) (F.μ.prod F.μ))(y:{i//¬p i}→Y):
    let L:=(Measure.pi (fun _:Subtype p=>F.μ)).prod R.μ
    let C:=doubleSection (pairedReads u) (selectedKacWindow F pos bp n R p S k) (selectedKacWindow F pos bp n R p S h)
    (L.prod L).real (Prod.mk y ⁻¹' C)≤((Measure.pi ν).prod (L.prod L)).real C*
      ∏i,(W (liteStart q i.val.val) (u i (y i)).1*W (liteStart q i.val.val) (u i (y i)).2):=by
  let L:=(Measure.pi (fun _:Subtype p=>F.μ)).prod R.μ
  let A:=selectedKacWindow F pos bp n R p S k
  let B:=selectedKacWindow F pos bp n R p S h
  let w:=fun (i:{j//¬p j})=>W (liteStart q i.val.val)
  exact paired_sparse_dom ν (fun _=>F.μ) L L u hu
      (selectedKacWindow_law F chain pos bp n R p S ne k ck).1
      (selectedKacWindow_law F chain pos bp n R p S ne h ch).1 w w
      (fun i=>h0 _ (litePos pos i.val.val))
      (dom pos bp cap n R p S ne range k ck hk) (dom pos bp cap n R p S ne range h ch hh) y
#print axioms physical_paired_density
end KiwiLean.R033
