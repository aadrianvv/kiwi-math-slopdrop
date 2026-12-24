import KiwiLean.P5d.BrownianMesh
import KiwiLean.P5d.EndpointGaussian

/-! The factorial clock is a common refinement of every fixed uniform
grid. Its finite-dimensional limits need only the single endpoint law. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
noncomputable section

variable {d m : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}
    {G : ProbabilityMeasure (VectorD d)} {B : ProbabilityMeasure (WalkPath d)}

def packet (G : ProbabilityMeasure (VectorD d)) (k : ℕ) :=
  Measure.pi (fun _ : Fin k ↦ (G : Measure (VectorD d)))

instance packet_isProbability (G : ProbabilityMeasure (VectorD d)) (k : ℕ) :
    IsProbabilityMeasure (packet G k) := by unfold packet; infer_instance

def gridLaw (G : ProbabilityMeasure (VectorD d)) (m : ℕ) :
    ProbabilityMeasure (Fin (m+2) → VectorD d) :=
  ⟨(packet G (m+1)).map (meshPrimitive (m+1)),inferInstance⟩

theorem grid_difference (v : Fin (m+1) → VectorD d) (b : Fin (m+1)) :
    meshPrimitive (m+1) v b.succ - meshPrimitive (m+1) v b.castSucc =
      (Real.sqrt (m+1:ℕ))⁻¹ • v b := by
  simp only [meshPrimitive,Fin.val_succ,Fin.val_castSucc,sum_range_succ,dite_eq_left b.isLt,
    smul_add,add_sub_cancel_left]

theorem WalkIID.block_grid_limit (h : WalkIID X (P : Measure Ω))
    (hg : MatchingGaussian X (P : Measure Ω) id (G : Measure (VectorD d))) (m : ℕ) :
    Tendsto (fun n ↦ meshLaw m (pathLaw P X ((m+1)*n))) atTop (𝓝 (gridLaw G m)) := by
  let Y (b : Fin (m+1)) (v : Fin (m+1) → VectorD d) := v b
  have hi : iIndepFun Y (packet G (m+1)) :=
    iIndepFun_pi (μ := fun _ : Fin (m+1) ↦ (G : Measure (VectorD d)))
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hy (b : Fin (m+1)) : MatchingGaussian X (P : Measure Ω) (Y b) (packet G (m+1)) :=
    fun L ↦ (hg L).comp (measurePreserving_eval
      (fun _ : Fin (m+1) ↦ (G : Measure (VectorD d))) b).hasLaw
  have hc := (h.block_clt (fun b ↦ measurable_pi_apply b) hi hy).continuous_comp
    (meshPrimitive_continuous (m+1))
  have hd : TendstoInDistribution (fun n ↦ meshSample m ∘ polygonal ((m+1)*n) ∘ X)
      atTop (meshPrimitive (m+1)) (fun _ ↦ (P : Measure Ω)) (packet G (m+1)) :=
    hc.congr (fun n ↦ Eventually.of_forall (primitive_walk m n X)) (Eventually.of_forall (fun _ ↦ rfl))
  simp_rw [meshLaw_pathLaw P h.measurable]
  exact hd.tendsto

theorem WalkIID.factorial_grid_limit (h : WalkIID X (P : Measure Ω))
    (hg : MatchingGaussian X (P : Measure Ω) id (G : Measure (VectorD d))) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ meshLaw m (pathLaw P X n.factorial)) atTop (𝓝 (gridLaw G m)) := by
  have ht := (Nat.tendsto_div_const_atTop (Nat.succ_ne_zero m)).comp factorial_tendsto_atTop
  refine ((h.block_grid_limit hg m).comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  change meshLaw m (pathLaw P X ((m+1)*(n.factorial/(m+1)))) = _
  rw [Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.succ_pos m) hn)]

private def meshDifference (m : ℕ) (z : Fin (m+2) → VectorD d) (b : Fin (m+1)) :=
  Real.sqrt (m+1:ℕ) • (z b.succ - z b.castSucc)

theorem increment_packet (he : meshLaw m B = gridLaw G m) :
    (B : Measure (WalkPath d)).map (fun f b ↦ normalizedIncrement m b f) =
      packet G (m+1) := by
  have hm : Measurable (meshDifference (d := d) m) := by unfold meshDifference; fun_prop
  have hdiff : meshDifference m ∘ meshPrimitive (d := d) (m+1) = id := by
    funext v b
    change Real.sqrt (m+1:ℕ) •
      (meshPrimitive (m+1) v b.succ - meshPrimitive (m+1) v b.castSucc) = v b
    rw [grid_difference,smul_inv_smul₀ (by positivity : 0 < Real.sqrt (m+1:ℕ)).ne']
  have hu : (B : Measure (WalkPath d)).map (meshSample m) =
      (packet G (m+1)).map (meshPrimitive (m+1)) := congrArg Subtype.val he
  change (B : Measure (WalkPath d)).map (meshDifference m ∘ meshSample m) = _
  rw [← Measure.map_map hm (meshSample_continuous m).measurable,hu,
    Measure.map_map hm (meshPrimitive_continuous _).measurable,hdiff,Measure.map_id]

theorem brownian_of_grid_laws
    (hg : MatchingGaussian X (P : Measure Ω) id (G : Measure (VectorD d)))
    (he : ∀ m : ℕ, meshLaw m B = gridLaw G m) : BrownianMesh X (P : Measure Ω) B := by
  have hi (m : ℕ) (b : Fin (m+1)) :
      HasLaw (normalizedIncrement m b) (G : Measure (VectorD d)) (B : Measure (WalkPath d)) := by
    have hh : HasLaw (fun f b ↦ normalizedIncrement m b f) (packet G (m+1))
        (B : Measure (WalkPath d)) :=
      ⟨(measurable_pi_iff.mpr (normalizedIncrement_measurable m)).aemeasurable,increment_packet (he m)⟩
    exact (measurePreserving_eval (fun _ : Fin (m+1) ↦ (G : Measure (VectorD d))) b).hasLaw.comp hh
  refine ⟨?_,?_,fun m b L ↦ (hg L).comp (hi m b)⟩
  · have hs : MeasurableSet {z : Fin 2 → VectorD d | z 0 = 0} :=
      (isClosed_eq (continuous_apply _) continuous_const).measurableSet
    have h₀ : meshNode 0 0 = 0 := by ext; simp [meshNode]
    have hz : ∀ᵐ z ∂(meshLaw 0 B : Measure (Fin 2 → VectorD d)), z 0 = 0 := by
      rw [he 0]
      exact (ae_map_iff (meshPrimitive_continuous 1).measurable.aemeasurable hs).mpr
        (Eventually.of_forall (fun z ↦ by simp [meshPrimitive]))
    have hstart := (ae_map_iff (meshSample_continuous 0).measurable.aemeasurable hs).mp hz
    simpa only [meshSample,h₀] using hstart
  · intro m
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun b ↦ (hi m b).aemeasurable)).mpr
    rw [increment_packet (he m)]
    exact congrArg Measure.pi (funext (fun b ↦ (hi m b).map_eq.symm))

#print axioms WalkIID.factorial_grid_limit
#print axioms brownian_of_grid_laws
end
end KiwiLean.P5d
