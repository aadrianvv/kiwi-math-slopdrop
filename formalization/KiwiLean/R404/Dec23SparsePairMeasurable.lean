import KiwiLean.R404.Dec23SparsePairReads
import KiwiLean.R404.Dec23PairProxyCap
import KiwiLean.R404.Dec23ActualGuardMoments
import KiwiLean.R404.Dec23GPSAreaCircle
/-! Genuine finite-site statistic and its cap under the common threshold labels.
Outer disk links are unlocalized plane paths: they are countable unions
of true walk cylinders, not assumed measurable variables. Old critical
weights can be sampled by the literal occupied-hex circle observable. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

theorem measurable_terminalPair (A B:Set Site):
    MeasurableSet {w:Config|terminalPair (openSites w) A B}:=by
  have E:{w:Config|terminalPair (openSites w) A B}=⋃x:A,{w:Config|hitsPiece (openSites w) x.val B}:=by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,hitsPiece,sitePiece,terminalPair]
    constructor
    · rintro ⟨x,xa,y,yb,P⟩;exact ⟨⟨x,xa⟩,y,P,yb⟩
    · rintro ⟨x,y,P,yb⟩;exact ⟨x.val,x.property,y,yb,P⟩
  rw [E]
  exact MeasurableSet.iUnion (fun x=>measurable_hit_terminal x.val B)

theorem measurable_occupied_circle (o:ℂ)(b:ℝ)(z:Site):
    MeasurableSet {w:Config|occupiedCircleGate o b w z}:=
  measurable_hit_terminal z {s|∃u∈tile s,dist u o=b}

private theorem measurable_decide_of_measurableSet {Ω:Type*}[MeasurableSpace Ω]
    (P:Ω→Prop)(m:MeasurableSet {x|P x}):Measurable (fun x=>decide (P x)):=by
  have E:(fun x=>decide (P x))=(fun x=>if x∈{u|P u} then true else false):=by
    funext x
    by_cases h:P x <;> simp [h]
  rw [E]
  exact Measurable.ite m measurable_const measurable_const

omit [Fintype ι] in
theorem measurable_true_signed_edge_data (p:Set.Icc (0:ℝ) 1)(W I:Finset Site)(idx:Site→ι)(Q:ι→Set Site)
    (G:ArmLabels→Site→Prop)(gm:∀z,MeasurableSet {v|G v z})(k:ℝ)(D:Finset (ι×ι)):
    Measurable (fun v=>trueEdgeData (openSites (shortcutThresholdConfig p v)) W I idx Q (G v) k D):=by
  let w:=shortcutThresholdConfig p
  have mw:Measurable w:=(measurePreserving_shortcutThresholdConfig p).measurable
  have weights (S:Finset Site)(i:ι):Measurable (fun v=>k*criticalCellWeight S idx (G v) i):=by
    apply measurable_const.mul
    apply Finset.measurable_sum S
    intro z _
    by_cases h:idx z=i
    · simpa only [h,true_and] using Measurable.ite (gm z) (measurable_const:Measurable (fun _:ArmLabels=>(1:ℝ)))
        (measurable_const:Measurable (fun _:ArmLabels=>(0:ℝ)))
    · simp [h]
  apply Measurable.prodMk _ ((Measurable.of_eval (weights W)).prodMk (Measurable.of_eval (weights I)))
  apply Measurable.of_eval
  intro e
  exact measurable_decide_of_measurableSet _ ((measurable_terminalPair (Q e.val.1) (Q e.val.2)).preimage mw)

theorem integrable_capped_signed_edge_read (p:Set.Icc (0:ℝ) 1)(W I:Finset Site)(idx:Site→ι)(Q:ι→Set Site)
    (G:ArmLabels→Site→Prop)(gm:∀z,MeasurableSet {v|G v z})(k:ℝ)(D:Finset (ι×ι))(J:Finset ι)
    (far:ι→Finset ι){φ:ℝ→ℝ}(hc:Continuous φ){C:ℝ}(cp:0≤C):
    Integrable (fun v=>min C (max 0 (pairAreaProbe far φ (deckPairDiagram D J
        (trueEdgeData (openSites (shortcutThresholdConfig p v)) W I idx Q (G v) k D))))) shortcutUniformProduct:=by
  let g:=fun v=>trueEdgeData (openSites (shortcutThresholdConfig p v)) W I idx Q (G v) k D
  have sm:=((cappedPairDiagram hc far cp).continuous.comp (continuous_deckDiagram D J)).measurable.comp
    (measurable_true_signed_edge_data p W I idx Q G gm k D)
  refine (integrable_const C).mono' sm.aestronglyMeasurable (ae_of_all _ (fun v=>?_))
  change ‖min C (max 0 (pairAreaProbe far φ (deckPairDiagram D J (g v))))‖≤C
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min cp (le_max_left _ _))]
  exact min_le_left _ _

#print axioms measurable_terminalPair
#print axioms integrable_capped_signed_edge_read
end KiwiLean.R404.Triangular.RecordCross
end
