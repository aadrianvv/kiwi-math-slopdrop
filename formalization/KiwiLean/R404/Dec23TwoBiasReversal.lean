import KiwiLean.R404.Dec23GPSUniformMarks
import KiwiLean.R398.Dec23CriticalColorReversal
/-! Global reversal of the actual iid uniform marks flips every site
simultaneously at any specified two levels, up to the true null
threshold ties. No coupling of two marginal Bernoulli laws is inferred. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSMarks
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
def reverseMarks (m:Marks):Marks:=fun i=>unitInterval.symm (m i)
theorem reverseMarks_preserving:MeasurePreserving reverseMarks markLaw markLaw:=by
  refine ⟨Measurable.of_eval (fun i=>unitInterval.measurable_symm.comp (measurable_pi_apply i)),?_⟩
  unfold reverseMarks markLaw
  rw [Measure.infinitePi_map_pi _ (fun _=>unitInterval.measurable_symm),unitInterval.measurePreserving_symm.map_eq]

theorem no_threshold_ties (p:Bias):∀ᵐ m ∂markLaw,∀i:Site,m i≠p:=by
  apply ae_all_iff.mpr
  intro i
  have E:MeasurePreserving (fun m:Marks=>m i) markLaw (volume:Measure Bias):=measurePreserving_eval_infinitePi (fun _:Site=>(volume:Measure Bias)) i
  exact E.quasiMeasurePreserving.ae ((volume:Measure Bias).ae_ne p)

theorem reverse_at_bias (p:Bias):
    ∀ᵐ m ∂markLaw, configuration (unitInterval.symm p) (reverseMarks m)=KiwiLean.R398.flipColors (configuration p m):=by
  filter_upwards [no_threshold_ties p] with m ne
  funext i
  change decide (unitInterval.symm (m i)≤unitInterval.symm p)=(!decide (m i≤p))
  simp only [unitInterval.symm_le_symm]
  rcases lt_or_gt_of_ne (ne i) with h|h
  · simp only [not_le.mpr h,decide_false,h.le,decide_true,Bool.not_true]
  · simp only [not_le.mpr h,decide_false,h.le,decide_true,Bool.not_false]

def pairFlags (p q:Bias)(m:Marks):Config×Config:=(configuration p m,configuration q m)
def reversedFlags (w:Config×Config):Config×Config:=(KiwiLean.R398.flipColors w.1,KiwiLean.R398.flipColors w.2)
theorem measurable_pairFlags (p q:Bias):Measurable (pairFlags p q):=
  (measurePreserving_configuration p).measurable.prodMk (measurePreserving_configuration q).measurable
theorem measurable_reversedFlags:Measurable reversedFlags:=
  (KiwiLean.R398.measurable_flipColors.comp measurable_fst).prodMk (KiwiLean.R398.measurable_flipColors.comp measurable_snd)
theorem two_bias_reversal (p q:Bias):
    (markLaw.map (pairFlags p q)).map reversedFlags=markLaw.map (pairFlags (unitInterval.symm p) (unitInterval.symm q)):=by
  let dst:=pairFlags (unitInterval.symm p) (unitInterval.symm q)
  have md:Measurable dst:=measurable_pairFlags _ _
  rw [Measure.map_map measurable_reversedFlags (measurable_pairFlags p q)]
  calc markLaw.map (reversedFlags ∘ pairFlags p q)=markLaw.map (dst∘reverseMarks):=by
         apply Measure.map_congr
         filter_upwards [reverse_at_bias p,reverse_at_bias q] with m a b
         exact Prod.ext a.symm b.symm
       _ = markLaw.map dst:=by rw [←Measure.map_map md reverseMarks_preserving.measurable,reverseMarks_preserving.map_eq]
#print axioms two_bias_reversal
end KiwiLean.R404.Triangular.GPSMarks