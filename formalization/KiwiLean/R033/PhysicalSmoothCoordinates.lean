import KiwiLean.R033.PhysicalSmoothWindow
import KiwiLean.R033.FourBoxMass
import KiwiLean.R033.PhysicalNoiseCoordinates
import KiwiLean.R033.ObservableFourReference
/-! An arbitrary Borel condition on a whole batch of original Gaussian
drivers (not merely their persistence chart) can be priced exactly on all
four signs/end orderings, before any conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
def noiseBatch {Y X:Type*}(e:ℕ→Y→X)(N:ℕ)(z:Y):Fin N→X:=fun i=>e i.val z
theorem noiseBatch_law {Y X:Type*}[MeasurableSpace Y][MeasurableSpace X]
    (W:Measure Y)[IsProbabilityMeasure W](μ:Measure X)[IsProbabilityMeasure μ](e:ℕ→Y→X)
    (ind:iIndepFun e W)(law:∀i,MeasurePreserving (e i) W μ)(N:ℕ):
    MeasurePreserving (noiseBatch e N) W (Measure.pi (fun _:Fin N=>μ)):=by
  constructor
  · exact Measurable.of_eval (fun i=>(law i.val).measurable)
  · exact ((ind.precomp (g:=fun i:Fin N=>i.val) Fin.val_injective).hasLaw_pi (fun i:Fin N=>(law i.val).hasLaw)).map_eq
def pairedBatch {Y X:Type*}(e:ℕ→Y→X×X)(N:ℕ)(z:Y):(Fin N→X)×(Fin N→X):=
  ((fun i=>(e i.val z).1),(fun i=>(e i.val z).2))
theorem pairedBatch_law {Y X:Type*}[MeasurableSpace Y][MeasurableSpace X]
    (W:Measure Y)[IsProbabilityMeasure W](μ:Measure X)[IsProbabilityMeasure μ](e:ℕ→Y→X×X)
    (ind:iIndepFun e W)(law:∀i,MeasurePreserving (e i) W (μ.prod μ))(N:ℕ):
    let η:=Measure.pi (fun _:Fin N=>μ)
    MeasurePreserving (pairedBatch e N) W (η.prod η):=by
  have P:=noiseBatch_law W (μ.prod μ) e ind law N
  exact (measurePreserving_arrowProdEquivProdArrow X X (Fin N) (fun _=>μ) (fun _=>μ)).comp P

theorem physical_batch_mass {Y X:Type*}[MeasurableSpace Y][MeasurableSpace X]
    (W:Measure Y)[IsProbabilityMeasure W](μ:Measure X)[IsProbabilityMeasure μ](e:ℕ→Y→X×X)
    (ind:iIndepFun e W)(law:∀i,MeasurePreserving (e i) W (μ.prod μ))(N:ℕ)
    (A:Set (Fin N→X))(meas:MeasurableSet A):
    let f:=fun z:Fin 3→Y=>(pairedBatch e N (z 0),pairedBatch e N (z 1))
    (Measure.pi (fun _:Fin 3=>W)).real (f ⁻¹' nestedFour (fun _=>A))=(Measure.pi (fun _:Fin N=>μ)).real A ^4:=by
  let η:=Measure.pi (fun _:Fin N=>μ)
  let f:=fun z:Fin 3→Y=>(pairedBatch e N (z 0),pairedBatch e N (z 1))
  have P:=pairedBatch_law W μ e ind law N
  have T:MeasurePreserving f (Measure.pi (fun _:Fin 3=>W)) ((η.prod η).prod (η.prod η)):=
    (P.prod P).comp (first_two_of_three W)
  change (Measure.pi (fun _:Fin 3=>W)).real (f ⁻¹' nestedFour (fun _=>A))=η.real A ^4
  rw [four_box_mass η _ f T (fun _=>A) (fun _=>meas)]
  simp only [Measure.real,Measure.pi_pi,ENNReal.toReal_pow,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def batchRead (F:FBM (1/2))(H:ℕ)(g:SmoothWeight): (Fin (prefixCover H)→F.Ω)→ℝ:=
  smoothWorldRead F (fun i v=>v i) (dyadOld H) (dyadNew H) (dyadOld_lt H) (fun _=>g)
def batchWall {ι:Type*}(F:FBM (1/2))(H:ℕ)(u:ι→SmoothWeight)(d:ι→ℝ):Set (Fin (prefixCover H)→F.Ω):=
  {v|∀i,batchRead F H (u i) v≤d i}
theorem batchWall_meas {ι:Type*}[Countable ι](F:FBM (1/2))(H:ℕ)(u:ι→SmoothWeight)(d:ι→ℝ):
    MeasurableSet (batchWall F H u d):=by
  simp only [batchWall,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (smooth_world_read_meas F _ (fun j=>measurable_pi_apply j) _ _ (dyadOld_lt H) _) measurable_const
theorem batchWall_same {Y ι:Type*}(F:FBM (1/2))(e:ℕ→Y→F.Ω)(H:ℕ)(u:ι→SmoothWeight)(d:ι→ℝ):
    (noiseBatch e (prefixCover H)) ⁻¹' batchWall F H u d={z|∀i,smoothActualRead F H e (u i) z≤d i}:=rfl
#print axioms physical_batch_mass
#print axioms batchWall_meas
end KiwiLean.R033
