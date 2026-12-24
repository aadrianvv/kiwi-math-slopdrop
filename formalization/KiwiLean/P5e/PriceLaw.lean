import KiwiLean.P5e.PriceStop

/-! Identify each live increment with a deterministic normalized window.
The restricted product is supplied by the general restart API applied
only at the constant time i/N. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory ProbabilityTheory Set Filter KiwiLean.P5d RestartD
open scoped NNReal ENNReal Topology Classical
noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (T : VectorD d →L[ℝ] E) (v : E) (f : E → ℝ)

def stepEnd (N : ℕ) (w : Piece d) := Real.sqrt ((N:ℝ)⁻¹) • T (w 1)
def stepMeasure (B : ProbabilityMeasure (Piece d)) (N : ℕ) :=
  (B : Measure (Piece d)).map (stepEnd T N)

theorem stepEnd_meas (N : ℕ) : Measurable (stepEnd T N) :=
  measurable_const.smul (T.continuous.measurable.comp (continuous_eval_const _).measurable)

instance (B : ProbabilityMeasure (Piece d)) (N : ℕ) : IsProbabilityMeasure (stepMeasure T B N) :=
  ⟨by rw [stepMeasure,Measure.map_apply (stepEnd_meas T N) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem jump_window {N : ℕ} (hN : 0 < N) (i : ℕ) (x : Path d) :
    stepEnd T N (normWindow ((N:ℝ)⁻¹).toNNReal (shift x (tick N i).toNNReal)) =
      jump (path T v x) N i := by
  have he : (tick N i).toNNReal + ((N:ℝ)⁻¹).toNNReal = (tick N (i+1)).toNNReal := by
    rw [tick_step,Real.toNNReal_add (show 0 ≤ tick N i by unfold tick; positivity)
      (show 0 ≤ (N:ℝ)⁻¹ by positivity)]
  have hp : 0 < (N:ℝ)⁻¹ := by positivity
  rw [stepEnd,normWindow_apply,time_one,mul_one,shift_apply,he,
    Real.coe_toNNReal _ hp.le,map_smul,smul_inv_smul₀ (by positivity),map_sub]
  unfold jump path project
  rw [sub_sub_sub_cancel_right]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)}

theorem local_mean (hB : BrownianMesh X μ B) (hf : Continuous f)
    (n : ℕ) (δ : ℝ)
    (hm : ∀ z, safe f n z → ∀ N : ℕ, 0 < N →
      (∫ y, gain f δ z y ∂stepMeasure T B N) = 0) :
    LocalMean (Law B) (path T v) (clock T v f n) f δ (stepMeasure T B) := by
  refine ⟨path_meas T v,fun x ↦ (clock_exhaust T v f hf x).stop n,
    fun N i _ _ ↦ (active_known T v f hf n δ N i).1,?_,?_⟩
  · intro N i hN _
    let g := fun x ↦ path T v x (tick N i)
    let s := (tick N i).toNNReal
    let R := ((N:ℝ)⁻¹).toNNReal
    let τ := fun _ : Path d ↦ (s:ℝ≥0∞)
    let A := active δ (clock T v f n) (path T v) N i
    have hg : Legal τ g := by
      refine ⟨path_meas T v _,fun x y _ hh ↦ ?_⟩
      change Agree (s:ℝ≥0∞).toNNReal x y at hh
      rw [ENNReal.toNNReal_coe] at hh
      change T (x s) - v = T (y s) - v
      rw [hh _ le_rfl]
    have hr : 0 < R := Real.toNNReal_pos.mpr (by positivity)
    have ha := (active_known T v f hf n δ N i).decided
    have hj := restart_joint hB (const_stop s) ha hr hg
    have he : (fun x ↦ (g x,jump (path T v x) N i)) =
        Prod.map id (stepEnd T N) ∘ (fun x ↦ (g x,normWindow R (fresh τ x))) := by
      funext x
      simp only [Function.comp_apply,Prod.map_apply,id_eq,fresh,τ,ENNReal.toNNReal_coe]
      exact Prod.ext rfl (jump_window T v hN i x).symm
    have hp : Measurable (fun x ↦ (g x,normWindow R (fresh τ x))) :=
      hg.1.prodMk ((normWindow_meas _).comp (fresh_meas (const_stop s)))
    change ((Law B).restrict A).map (fun x ↦ (g x,jump (path T v x) N i)) =
      (((Law B).restrict A).map g).prod (stepMeasure T B N)
    rw [he,← Measure.map_map (measurable_id.prodMap (stepEnd_meas T N)) hp,hj,
      ← Measure.map_prod_map _ _ measurable_id (stepEnd_meas T N),Measure.map_id]
    rfl
  · intro N i hN _ x ht
    exact hm _ ((clock_exhaust T v f hf x).before n _
      ⟨by unfold tick; positivity,ht⟩) N hN

#print axioms local_mean
end
end KiwiLean.P5e.Cone.Mesh
