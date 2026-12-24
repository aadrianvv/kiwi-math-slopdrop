import KiwiLean.P5e.RestartDStop
import KiwiLean.P5e.ConeKilled

namespace KiwiLean.P5e.RestartD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def project (T : VectorD d →L[ℝ] E) (t : ℝ) (x : Path d) := T (x t.toNNReal)

def target (T : VectorD d →L[ℝ] E) (v : E) (K : Set E) :=
  {z | T z - v ∈ K}

def survives (T : VectorD d →L[ℝ] E) (v : E) (K : Set E) (t : ℝ) :=
  {x | ENNReal.ofReal t < hit (target T v K) x}

theorem target_closed (T : VectorD d →L[ℝ] E) (v : E) {K : Set E} (hK : IsClosed K) :
    IsClosed (target T v K) :=
  hK.preimage (T.continuous.sub continuous_const)

variable [MeasurableSpace E] [BorelSpace E]

theorem project_meas (T : VectorD d →L[ℝ] E) (t : ℝ) :
    Measurable (project T t) :=
  T.continuous.measurable.comp (continuous_eval_const t.toNNReal).measurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem survives_known (T : VectorD d →L[ℝ] E) (v : E) {K : Set E} (hK : IsClosed K)
    (t : ℝ) : Known t.toNNReal (survives T v K t) :=
  (hit_stop (target_closed T v hK)).survival t.toNNReal

theorem project_law (hB : BrownianMesh X μ B) (T : VectorD d →L[ℝ] E)
    {t : ℝ} (ht : 0 < t) :
    (Law B).map (fun x => (√t)⁻¹ • project T t x) =
      (B : Measure (Piece d)).map (fun w => T (w 1)) := by
  let f (w : Piece d) := T (w 1)
  have hm : Measurable f := T.continuous.measurable.comp (continuous_eval_const _).measurable
  have he : (fun x => (√t)⁻¹ • project T t x) = f ∘ normWindow t.toNNReal := by
    funext x
    change (√t)⁻¹ • T (x t.toNNReal) = T (normWindow t.toNNReal x 1)
    rw [normWindow_apply,time_one,mul_one,Real.coe_toNNReal t ht.le,map_smul]
  rw [he,← Measure.map_map hm (normWindow_meas (d := d) _),
    (normWindow_law hB (Real.toNNReal_pos.mpr ht)).map_eq]

omit [MeasurableSpace E] [BorelSpace E] in
theorem increment_eq (T : VectorD d →L[ℝ] E) {t : ℝ} (ht : 0 < t) :
    Cone.increment (project T) t =
      (fun w : Piece d => T (w 1)) ∘ normWindow t.toNNReal ∘
        fresh (fun _ : Path d => ENNReal.ofReal t) := by
  have hs : t.toNNReal + t.toNNReal = (2*t).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal t ht.le,
      Real.coe_toNNReal (2*t) (by positivity),two_mul]
  funext x
  change (√t)⁻¹ • (T (x (2*t).toNNReal) - T (x t.toNNReal)) =
    T (normWindow t.toNNReal (shift x (↑t.toNNReal : ℝ≥0∞).toNNReal) 1)
  rw [ENNReal.toNNReal_coe,normWindow_apply,time_one,mul_one,Real.coe_toNNReal t ht.le,
    shift_apply,hs,map_smul,map_sub]

/-- The killed process sees ordinary increments on each surviving prefix.
No pointwise independence of the survival event and the endpoint is asserted. -/
theorem deterministicLaw (hB : BrownianMesh X μ B) (T : VectorD d →L[ℝ] E)
    (v : E) {K : Set E} (hK : IsClosed K) :
    Cone.DeterministicLaw (Law B) ((B : Measure (Piece d)).map (fun w => T (w 1)))
      (project T) v K (survives T v K) := by
  refine ⟨fun t _ => project_meas T t,?_,?_,fun _ ht => project_law hB T ht,?_⟩
  · intro s t h x hx
    exact (ENNReal.ofReal_le_ofReal h).trans_lt hx
  · intro t _ x hx he
    exact not_le_of_gt hx (hit_le (F := target T v K) (x := x) (t := t.toNNReal) he)
  · intro t ht A C ha hc
    have hc' : Continuous (fun y : E => (√t)⁻¹ • (y-v)) :=
      continuous_const.smul (continuous_id.sub continuous_const)
    have hm : Measurable (Cone.endpoint (project T) v t) :=
      hc'.measurable.comp (project_meas T t)
    have hs := survives_known T v hK t
    have hp : Known t.toNNReal (Cone.endpoint (project T) v t ⁻¹' A ∩ survives T v K t) := by
      refine ⟨(ha.preimage hm).inter hs.1,fun x y he => ?_⟩
      have hh : Cone.endpoint (project T) v t x = Cone.endpoint (project T) v t y := by
        unfold Cone.endpoint project
        rw [he _ le_rfl]
      exact and_congr (show Cone.endpoint (project T) v t x ∈ A ↔
        Cone.endpoint (project T) v t y ∈ A from by rw [hh]) (hs.2 x y he)
    have hf : Measurable (fun w : Piece d => T (w 1)) :=
      T.continuous.measurable.comp (continuous_eval_const _).measurable
    rw [inter_right_comm,increment_eq T ht,preimage_comp,Measure.map_apply hf hc]
    exact restart_window hB (const_stop t.toNNReal) hp.decided (Real.toNNReal_pos.mpr ht)
      (hc.preimage hf)

#print axioms deterministicLaw

end
end KiwiLean.P5e.RestartD
