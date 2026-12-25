import KiwiLean.R007.ExactFullWeakLatticeBridge
import KiwiLean.R007.ExactPinnedOutsideMeasure
/-! Genuine weak convergence of the rescaled outside records on two
exact integer area fibers to the Gaussian-density-weighted outside
law. In particular this can be tested by any finite moving collection
of continuous inequalities whose limiting minimum has no boundary atom. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

def paidRecords {E Ω:Type*}[MeasurableSpace E][MeasurableSpace Ω]
    (μ:Measure Ω)[IsFiniteMeasure μ](X:Ω→E)(a b:ReserveSequence)(j:ℕ)(T U:Ω→ℕ):FiniteMeasure E:=
  let p:=outsidePin μ (a.law j) (b.law j) T U (a.target j) (b.target j)
  letI :IsFiniteMeasure p:=by dsimp[p,outsidePin];infer_instance
  ⟨((a.sd j*b.sd j).toNNReal • p.map X:Measure E),inferInstance⟩

def normalMark {E:Type*}[TopologicalSpace E](u v:C(E,ℝ)):E→ᵇℝ:=
  boundedNormal.compContinuous u*boundedNormal.compContinuous v

theorem normalMark_nonneg {E:Type*}[TopologicalSpace E](u v:C(E,ℝ))(x:E):
    0≤normalMark u v x:=by
  change 0≤normalDensity (u x)*normalDensity (v x);unfold normalDensity;positivity

def limitingRecords {E Ω:Type*}[TopologicalSpace E][MeasurableSpace E][MeasurableSpace Ω]
    (ν:Measure Ω)[IsProbabilityMeasure ν](Z:Ω→E)(u v:C(E,ℝ)):FiniteMeasure E:=
  let H:=normalMark u v
  let W:=ν.withDensity (fun x=>ENNReal.ofReal (H (Z x)))
  letI :IsFiniteMeasure W:=isFiniteMeasure_withDensity (by
    apply ne_of_lt
    calc (∫⁻x,ENNReal.ofReal (H (Z x)) ∂ν)≤∫⁻_:Ω,ENNReal.ofReal ‖H‖ ∂ν:=
          lintegral_mono fun x=>ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (H.norm_coe_le_norm (Z x)))
         _<∞:=by simp)
  ⟨W.map Z,inferInstance⟩

theorem true_two_pin_record_limit {E Ω':Type*}{Ω:ℕ→Type*}
    [TopologicalSpace E][MeasurableSpace E][BorelSpace E]
    [∀j,MeasurableSpace (Ω j)][MeasurableSpace Ω']
    (μ:∀j,Measure (Ω j))[∀j,IsProbabilityMeasure (μ j)](ν:Measure Ω')[IsProbabilityMeasure ν]
    (X:∀j,Ω j→E)(Z:Ω'→E)(xm:∀j,Measurable (X j))(zm:Measurable Z)
    (weak:TendstoInDistribution X atTop Z μ ν)
    (a b:ReserveSequence)(T U:∀j,Ω j→ℕ)(hmT:∀j,Measurable (T j))(hmU:∀j,Measurable (U j))
    (u v:C(E,ℝ))(gu:∀j x,signedPosition a j (T j x)=u (X j x))
    (gv:∀j x,signedPosition b j (U j x)=v (X j x)):
    Tendsto (fun j=>paidRecords (μ j) (X j) a b j (T j) (U j)) atTop
       (𝓝 (limitingRecords ν Z u v)):=by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  let W:=normalMark u v
  let H:=whole_two_geometric_bridge μ ν X Z weak a b T U hmT hmU u v F gu gv
  have eq:(∫x,F x ∂(limitingRecords ν Z u v:Measure E))=
           ∫x,F (Z x)*(normalDensity (u (Z x))*normalDensity (v (Z x))) ∂ν:=by
    change (∫x,F x ∂(ν.withDensity (fun x=>ENNReal.ofReal (W (Z x)))).map Z)=_
    rw [integral_map zm.aemeasurable F.continuous.aestronglyMeasurable]
    change (∫x,F (Z x) ∂ν.withDensity (ENNReal.ofReal ∘ W ∘ Z))=_
    rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp (W.continuous.measurable.comp zm))
        (ae_of_all ν (fun _=>ENNReal.ofReal_lt_top))]
    apply integral_congr_ae;apply ae_of_all;intro x
    change (ENNReal.ofReal (W (Z x))).toReal • F (Z x)=_
    rw [ENNReal.toReal_ofReal (normalMark_nonneg u v _),smul_eq_mul];exact mul_comm _ _
  rw[eq];apply H.congr;intro j
  have cpos:0≤a.sd j*b.sd j:=mul_nonneg ((reserve_signal_diverges a).1 j).le ((reserve_signal_diverges b).1 j).le
  change _=∫x,F x ∂((a.sd j*b.sd j).toNNReal •
    ((outsidePin (μ j) (a.law j) (b.law j) (T j) (U j) (a.target j) (b.target j)).map (X j)):Measure E)
  rw [integral_smul_nnreal_measure,integral_map (xm j).aemeasurable F.continuous.aestronglyMeasurable,
    outsidePin_test _ _ _ _ _ (hmT j) (hmU j),NNReal.smul_def,Real.coe_toNNReal _ cpos,smul_eq_mul,
    ←integral_const_mul]
  apply integral_congr_ae;apply ae_of_all;intro x;ring

#print axioms true_two_pin_record_limit
end KiwiLean.R007.BlockFourier.MacroBridge
