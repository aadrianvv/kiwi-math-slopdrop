import KiwiLean.R007.ActualCutCoupling
import KiwiLean.R007.EndpointSeries
/-! Passage from the finite original Boltzmann capped differences to a
single infinite exponential endpoint in the actual common coupling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

def readPairs (d:ℕ) (z:RefSpace) (i:Fin d):ℝ×ℝ:=z (i.val+1)
def readWings (d:ℕ) (z:RefSpace) : (Fin d→ℝ)×(Fin d→ℝ) :=
  MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d) (readPairs d z)

theorem readWings_law (d:ℕ) : MeasurePreserving (readWings d) refLaw
    ((expNoise d).prod (expNoise d)) := by
  let P:Measure (Fin d→ℝ×ℝ):=Measure.pi fun _=>unitExp.prod unitExp
  have E : MeasurePreserving (readPairs d) refLaw P := by
    constructor
    · unfold readPairs;fun_prop
    · have inj:Function.Injective (fun i:Fin d=>i.val+1):=by intro i j eq;apply Fin.ext;dsimp at eq;omega
      change (Measure.infinitePi fun _:ℕ=>unitExp.prod unitExp).map (fun z i=>z (i.val+1)) = Measure.pi fun _:Fin d=>unitExp.prod unitExp
      rw [←Measure.infinitePi_eq_pi] 
      exact Measure.map_infinitePi_infinitePi_of_inj (P:=fun _:ℕ=>unitExp.prod unitExp) inj
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) (fun _=>unitExp) (fun _=>unitExp)).comp E

theorem readWings_rounded (M:ℝ) (hM:0<M) (d:ℕ) :
  refLaw.map (Prod.map (roundWing M) (roundWing M) ∘ readWings d) =
    pairLaw (boltzTilt M hM) d := by
  rw [←Measure.map_map ((measurable_roundWing M).prodMap (measurable_roundWing M)) (readWings_law d).measurable,
    (readWings_law d).map_eq,true_two_wing_law M hM]

def actualEnd (M:ℝ) (d k:ℕ) (z:RefSpace):ℝ:=
  ((cappedMass k (roundWing M (readWings d z).1):ℝ)-
   (cappedMass k (roundWing M (readWings d z).2):ℝ))/M

theorem sum_all_pos (d:ℕ) (f:ℕ→ℝ) :
    (∑i:Fin d,f (i.val+1))=∑i∈Ioc 0 d,f i := by
  apply sum_bij (fun i _=>i.val+1)
  · intro i _;simp only [mem_Ioc];constructor <;> omega
  · intro i _ j _ eq;apply Fin.ext;omega
  · intro a ha;rcases mem_Ioc.mp ha with ⟨hl,hu⟩
    exact ⟨⟨a-1,by omega⟩,mem_univ _,by dsimp;omega⟩
  · intro _ _;rfl

theorem readWings_contrast (d k:ℕ) (z:RefSpace) :
    expCut k (readWings d z).1 - expCut k (readWings d z).2 =
      expBasket (capRatio k) (Ioc 0 d) z := by
  change (∑i:Fin d,meshWeight k i.val*(z (i.val+1)).1)-
    (∑i:Fin d,meshWeight k i.val*(z (i.val+1)).2)=_
  rw [←sum_sub_distrib]
  calc
    _ = ∑i:Fin d,capRatio k (i.val+1)*lap (z (i.val+1)) := by
      apply sum_congr rfl;intro i _
      simp [meshWeight,capRatio,lap,mul_sub]
    _ = _ := sum_all_pos d (fun i=>capRatio k i*lap (z i))

theorem measurable_signedCutError {d:ℕ} (M:ℝ) (k:ℕ) : Measurable (@signedCutError d M k) := by
  let f:=rowLoss (fun i:Fin d=>meshStep M i.val) (fun i=>meshWeight k i.val)
  have F : Measurable f := by change Measurable (fun x:Fin d→ℝ=>∑ i:Fin d,meshWeight k i.val*roundingLoss (meshStep M i.val) (x i));fun_prop
  rw [show (@signedCutError d M k)=(fun z=>f z.1-f z.2) by funext z;exact signedCutError_eq M k z]
  exact (F.comp measurable_fst).sub (F.comp measurable_snd)

theorem actualEnd_error (M:ℝ) (hM:0<M) (d k:ℕ) :
  (∫z,(expBasket (capRatio k) (Ioc 0 d) z-actualEnd M d k z)^2 ∂refLaw)≤
    (d:ℝ)*(k:ℝ)^2/(2*M^2) := by
  have C : ∀z:RefSpace, expBasket (capRatio k) (Ioc 0 d) z-actualEnd M d k z =
      signedCutError M k (readWings d z) := by
    intro z;rw [←readWings_contrast];rfl
  simp_rw [C]
  let P:=readWings_law d
  calc
    _ = ∫ y:(Fin d→ℝ)×(Fin d→ℝ),(signedCutError M k y)^2 ∂refLaw.map (readWings d) := by
        rw [integral_map P.measurable.aemeasurable (measurable_signedCutError M k |>.pow_const 2 |>.aestronglyMeasurable)]
    _ ≤ _ := by rw [P.map_eq];exact true_capped_tests_mse M hM d k

#print axioms readWings_rounded
#print axioms actualEnd_error
end KiwiLean.R007.BlockFourier
