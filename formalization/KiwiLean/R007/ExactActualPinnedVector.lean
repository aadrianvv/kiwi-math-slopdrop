import KiwiLean.R007.ExactPinnedLoadMatrix
import KiwiLean.R007.ExactConditionedTerminalCF
/-! Full finite-dimensional convergence after fixing the *original*
integer area of a terminal two-wing partition array, for arbitrary
physical loads and moving, possibly nonzero centered targets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace Matrix Interval
namespace AreaMarkSequence
variable {M:ℕ→ℝ}{P:∀k,0<M k}

theorem eventually_feasible (h:AreaMarkSequence M P)(large:Tendsto M atTop atTop):
   ∀ᶠ k in atTop,h.law k (h.pin k)≠0:=by
  have H:=(h.modal_unmarked large).eventually (Ioi_mem_nhds (density_pos (areaCoeff_pos h.ap h.ab) h.ξ))
  filter_upwards [H] with k hk
  intro z;rw [measureReal_def,z,ENNReal.toReal_zero,mul_zero] at hk;exact (lt_irrefl _ hk)

def originalConditional (h:AreaMarkSequence M P)(k:ℕ):Measure (h.Space k):=
  if h.law k (h.pin k)=0 then h.law k else ProbabilityTheory.cond (h.law k) (h.pin k)
instance (h:AreaMarkSequence M P)(k:ℕ):IsProbabilityMeasure (h.originalConditional k):=by
  unfold originalConditional;split_ifs with h0
  · infer_instance
  · exact cond_isProbabilityMeasure h0

def physicalRecord {j:ℕ}(h:AreaMarkSequence M P)(F G:ℝ→RecordSpace j)(k:ℕ)(v:h.Space k):RecordSpace j:=
  let p:=@rawRates (h.w k) (M k) (P k) (h.L k)
  vectorRecord p (loadRow (M k) (h.L k) F) v.1+vectorRecord p (loadRow (M k) (h.L k) G) v.2

theorem physicalRecord_char {j:ℕ}(h:AreaMarkSequence M P)(F G:ℝ→RecordSpace j)(k:ℕ)(v:h.Space k)(t:RecordSpace j):
  phase ⟪h.physicalRecord F G k v,t⟫=h.test (fun y=>⟪F y,t⟫) (fun y=>⟪G y,t⟫) k v:=by
  unfold physicalRecord test combinedMark
  simp only [inner_add_left,vector_projection]
  have E(J:ℝ→RecordSpace j)(i:Fin (h.w k)):⟪loadRow (M k) (h.L k) J i,t⟫
      =scalarRecord (M k) (h.L k) (fun y=>⟪J y,t⟫) i:=by rw[loadRow,real_inner_smul_left,scalarRecord];ring
  simp only [E]

def conditionalMean {j:ℕ}(h:AreaMarkSequence M P)(F G:ℝ→RecordSpace j):RecordSpace j:=
  (-h.ξ/areaCoeff h.a h.b) • crossRecord h.a h.b F G

theorem genuine_pinned_vector {j:ℕ}(h:AreaMarkSequence M P)(large:Tendsto M atTop atTop)
    (F G:ℝ→RecordSpace j)(fc:Continuous F)(gc:Continuous G):
    TendstoInDistribution (h.physicalRecord F G) atTop id h.originalConditional
        (multivariateGaussian (h.conditionalMean F G) (conditionalMatrix h.a h.b F G)):=by
  apply TendstoInDistribution.of_tendsto_charFun (fun k=>(measurable_of_countable _).aemeasurable) measurable_id.aemeasurable
  intro t
  let f:=fun y=>⟪F y,t⟫;let g:=fun y=>⟪G y,t⟫
  let A:=areaCoeff h.a h.b;let B:=crossCoeff h.a h.b f g;let C:=markCoeff h.a h.b f g
  have X:=h.exact_conditional_characteristic large f g (fc.inner continuous_const) (gc.inner continuous_const)
  rw [Measure.map_id,charFun_multivariateGaussian (conditionalMatrix_psd h.ap h.ab.le F G fc gc)]
  have mt:⟪t,h.conditionalMean F G⟫=-h.ξ*B/A:=by
    rw [real_inner_comm,conditionalMean,real_inner_smul_left,cross_projection h.ap h.ab.le F G fc gc t]
    dsimp[A,B,f,g];ring
  have vt:=conditionalMatrix_projection h.ap h.ab F G fc gc t
  change t ⬝ᵥ conditionalMatrix h.a h.b F G *ᵥ t=C-B^2/A at vt
  rw [mt,vt]
  have eq:conditionalSignature A B C h.ξ=Complex.exp (((-h.ξ*B/A:ℝ):ℂ)*Complex.I-(((C-B^2/A):ℝ):ℂ)/2):=by
    unfold conditionalSignature phase
    rw [Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring
  rw [←eq];apply X.congr'
  filter_upwards [h.eventually_feasible large] with k hk
  rw [charFun_apply,integral_map (measurable_of_countable _).aemeasurable (by fun_prop),originalConditional,ite_eq_right hk]
  apply integral_congr_ae;apply ae_of_all;intro v
  exact (h.physicalRecord_char F G k v t).symm

#print axioms genuine_pinned_vector
end AreaMarkSequence
end KiwiLean.R007.BlockFourier.MacroBridge
