import KiwiLean.R033.DyadCoordinates
import Mathlib.Probability.Independence.InfinitePi
/-! Join the complete dyadic arrays into *one genuine ordinary iid
coefficient stream*. The pushforward is its full infinite product law,
not just a table of one-site marginals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

abbrev DyadRows:=∀i:ℕ,Fin ((2^i)*2)→ℝ
def flattenDyads (r:DyadRows):ℕ→ℝ:=
  MeasurableEquiv.piCongrLeft (fun _:ℕ=>ℝ) dyadSiteEquiv
    ((MeasurableEquiv.piCurry (fun (i:ℕ) (_:Fin ((2^i)*2))=>ℝ)).symm r)

theorem flattenDyads_site (r:DyadRows)(i:ℕ)(v:Fin ((2^i)*2)):
    flattenDyads r (dyadSiteEquiv ⟨i,v⟩)=r i v:=by
  unfold flattenDyads
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem dyadic_rows_to_iid (ν:Measure ℝ)[IsProbabilityMeasure ν]:
    MeasurePreserving flattenDyads (Measure.infinitePi (fun i:ℕ=>Measure.pi (fun _:Fin ((2^i)*2)=>ν)))
        (Measure.infinitePi (fun _:ℕ=>ν)):=by
  let V:=fun (i:ℕ)(_j:Fin ((2^i)*2))=>ν
  let e:=MeasurableEquiv.piCurry (fun (i:ℕ) (_:Fin ((2^i)*2))=>ℝ)
  let d:=MeasurableEquiv.piCongrLeft (fun _:ℕ=>ℝ) dyadSiteEquiv
  have E:MeasurePreserving e.symm (Measure.infinitePi (fun i:ℕ=>Measure.pi (V i))) (Measure.infinitePi (fun _p:DyadSite=>ν)):=by
    constructor
    · exact e.symm.measurable
    · simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_piCurry_symm V
  have D:MeasurePreserving d (Measure.infinitePi (fun _p:DyadSite=>ν)) (Measure.infinitePi (fun _:ℕ=>ν)):=
    ⟨d.measurable,Measure.infinitePi_map_piCongrLeft (fun _:ℕ=>ν) dyadSiteEquiv⟩
  exact D.comp E

theorem genuine_iid_from_dyadic_blocks {Ω:Type*}[MeasurableSpace Ω]
    (W:Measure Ω)(ν:Measure ℝ)[IsProbabilityMeasure ν](r:(i:ℕ)→Ω→Fin ((2^i)*2)→ℝ)
    (rlaw:∀i,MeasurePreserving (r i) W (Measure.pi (fun _:Fin ((2^i)*2)=>ν)))(ind:iIndepFun r W):
    MeasurePreserving (fun w=>flattenDyads (fun i=>r i w)) W (Measure.infinitePi (fun _:ℕ=>ν)):=by
  let f:=fun w:Ω=>fun i=>r i w
  have mf:Measurable f:=Measurable.of_eval (fun i=>(rlaw i).measurable)
  have joint:MeasurePreserving f W (Measure.infinitePi (fun i:ℕ=>Measure.pi (fun _:Fin ((2^i)*2)=>ν))):=
    ⟨mf,(ind.hasLaw_infinitePi (fun i=>(rlaw i).hasLaw) mf.aemeasurable).map_eq⟩
  exact (dyadic_rows_to_iid ν).comp joint
#print axioms genuine_iid_from_dyadic_blocks
end KiwiLean.R033