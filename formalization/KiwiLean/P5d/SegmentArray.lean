import KiwiLean.P5d.LawLimit
import KiwiLean.P5d.MeshRecovery
import KiwiLean.P5d.BrownianMesh

/-! Exact finite subdivisions of the normalized path segments. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d N m r : ℕ} {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

private def weave (h : N*(m+1) = r+1) (p : Fin N × Fin (m+1)) : Fin (r+1) :=
  ⟨(m+1)*p.1.val+p.2.val,by
    have hu := Nat.mul_le_mul_left (m+1) (show p.1.val+1 ≤ N from p.1.isLt)
    rw [Nat.mul_succ,Nat.mul_comm (m+1) N,h] at hu
    omega⟩

private theorem weave_inj (h : N*(m+1) = r+1) : Function.Injective (weave h) := by
  intro p q hp
  have he (z : Fin N × Fin (m+1)) : (weave h z).val/(m+1) = z.1.val := by
    change ((m+1)*z.1.val+z.2.val)/(m+1) = _
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.succ_pos m),
      Nat.div_eq_of_lt z.2.isLt,zero_add]
  have h₁ : p.1.val = q.1.val := by rw [← he p,← he q,hp]
  have h₂ : (m+1)*p.1.val+p.2.val = (m+1)*q.1.val+q.2.val := congrArg Fin.val hp
  rw [h₁] at h₂
  exact Prod.ext (Fin.ext h₁) (Fin.ext (Nat.add_left_cancel h₂))

private theorem block_node (hN : 0 < N) (h : N*(m+1) = r+1)
    (b : Fin N) (i : Fin (m+2)) (j : Fin (r+2))
    (hj : j.val = (m+1)*b.val+i.val) :
    blockTime hN b (meshNode m i) = meshNode r j := by
  have hr : (r:ℝ)+1 = (N:ℝ)*((m:ℝ)+1) := by exact_mod_cast h.symm
  apply Subtype.ext
  change ((b.val:ℝ)+(i.val:ℝ)/((m:ℝ)+1))/N = (j.val:ℝ)/((r:ℝ)+1)
  rw [hr,hj]
  push_cast
  field_simp

private theorem sub_increment (hN : 0 < N) (h : N*(m+1) = r+1)
    (p : Fin N × Fin (m+1)) (f : WalkPath d) :
    normalizedIncrement m p.2 (segment hN p.1 f) = normalizedIncrement r (weave h p) f := by
  have he := block_node hN h p.1 p.2.succ (weave h p).succ
    (by change ((m+1)*p.1.val+p.2.val)+1 = (m+1)*p.1.val+(p.2.val+1); omega)
  have he' := block_node hN h p.1 p.2.castSucc (weave h p).castSucc rfl
  change Real.sqrt (m+1:ℕ) •
    (Real.sqrt N • (f (blockTime hN p.1 (meshNode m p.2.succ)) - f (blockTime hN p.1 0)) -
      Real.sqrt N • (f (blockTime hN p.1 (meshNode m p.2.castSucc)) - f (blockTime hN p.1 0))) =
      Real.sqrt (r+1:ℕ) • (f (meshNode r (weave h p).succ) - f (meshNode r (weave h p).castSucc))
  have hr : Real.sqrt (r+1:ℕ) = Real.sqrt (m+1:ℕ) * Real.sqrt N := by
    rw [← h,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),mul_comm]
  rw [he,he',← smul_sub,sub_sub_sub_cancel_right,smul_smul,hr]

private theorem same_gaussian {Y Z : WalkPath d → VectorD d}
    (hy : Measurable Y) (hz : Measurable Z)
    (hY : MatchingGaussian X μ Y (B : Measure (WalkPath d)))
    (hZ : MatchingGaussian X μ Z (B : Measure (WalkPath d))) :
    IdentDistrib Y Z (B : Measure (WalkPath d)) (B : Measure (WalkPath d)) := by
  let Q := (B : Measure (WalkPath d))
  have ht : TendstoInDistribution (fun _ : ℕ ↦ Y) atTop Z (fun _ ↦ Q) Q := by
    refine distribution_of_linear_char (fun _ ↦ hy) hz ?_
    intro L
    have hm : Q.map (fun ω ↦ L (Y ω)) = Q.map (fun ω ↦ L (Z ω)) :=
      (hY L).map_eq.trans (hZ L).map_eq.symm
    rw [hm]
    exact tendsto_const_nhds
  exact ⟨hy.aemeasurable,hz.aemeasurable,tendstoInDistribution_unique _
    (tendstoInDistribution_const hy.aemeasurable) ht⟩

theorem BrownianMesh.segment_array (hB : BrownianMesh X μ B) (hN : 0 < N) (m : ℕ) :
    IdentDistrib
      (fun f (p : Fin N × Fin (m+1)) ↦ normalizedIncrement m p.2 (segment hN p.1 f))
      (fun y : Fin N → WalkPath d ↦ fun p : Fin N × Fin (m+1) ↦ normalizedIncrement m p.2 (y p.1))
      (B : Measure (WalkPath d)) (Measure.pi (fun _ : Fin N ↦ (B : Measure (WalkPath d)))) := by
  let r := N*(m+1)-1
  have hr : N*(m+1) = r+1 := (Nat.sub_add_cancel (by positivity : 0 < N*(m+1))).symm
  simp_rw [sub_increment hN hr]
  refine IdentDistrib.pi (X := fun p : Fin N × Fin (m+1) ↦ normalizedIncrement (d := d) r (weave hr p))
    (Y := fun (p : Fin N × Fin (m+1)) (y : Fin N → WalkPath d) ↦
      normalizedIncrement m p.2 (y p.1))
    ?_ ((hB.independent r).precomp (weave_inj hr))
    (independent_array (Fin N) (normalizedIncrement_measurable m) (hB.independent m))
  intro p
  refine (same_gaussian (normalizedIncrement_measurable r _) (normalizedIncrement_measurable m p.2)
    (hB.gaussian r (weave hr p)) (hB.gaussian m p.2)).trans ?_
  have hp := measurePreserving_eval (fun _ : Fin N ↦ (B : Measure (WalkPath d))) p.1
  exact (show IdentDistrib id (Function.eval p.1)
    (B : Measure (WalkPath d)) (Measure.pi (fun _ : Fin N ↦ (B : Measure (WalkPath d)))) from
      ⟨measurable_id.aemeasurable,hp.measurable.aemeasurable,
        Measure.map_id.trans hp.map_eq.symm⟩).comp (normalizedIncrement_measurable _ _)

#print axioms BrownianMesh.segment_array
end
end KiwiLean.P5d
