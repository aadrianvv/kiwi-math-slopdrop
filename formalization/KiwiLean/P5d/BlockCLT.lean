import KiwiLean.P5d.ProjectedCLT
import KiwiLean.P5d.FiniteLevy

/-! Joint convergence of a fixed number of independent block sums.
After projecting the entire vector of sums, the scalar characteristic
function factors over *individual* increments. No vector-valued CLT
or product-measure convergence theorem is assumed. -/
namespace KiwiLean.P5d
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {d K n : ℕ} {X : Ω → ℕ → VectorD d} {Y : Fin K → Ω' → VectorD d}
    {μ : Measure Ω} {ν : Measure Ω'}

def blockSums (K n : ℕ) (X : Ω → ℕ → VectorD d) (ω : Ω) (b : Fin K) :=
  (Real.sqrt n)⁻¹ • ∑ j : Fin n, X ω (n*b.val+j.val)

theorem blockSums_measurable (K n : ℕ) (hX : Measurable X) :
    Measurable (blockSums K n X) := by
  apply measurable_pi_iff.mpr
  intro b
  exact (Finset.measurable_fun_sum _ (fun (j : Fin n) _ ↦
    (measurable_pi_apply (n*b.val+j.val)).comp hX)).const_smul (Real.sqrt n)⁻¹

private def clockIndex (p : Fin K × Fin n) := n*p.1.val+p.2.val

private theorem clock_injective : Function.Injective (clockIndex (K := K) (n := n)) := by
  intro p q hp
  have he (r : Fin K × Fin n) : clockIndex r / n = r.1.val := by
    have hn : 0 < n := Nat.zero_le _ |>.trans_lt r.2.isLt
    rw [clockIndex,Nat.add_comm,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt r.2.isLt,zero_add]
  have h₁ : p.1.val = q.1.val := by rw [← he p,← he q,hp]
  unfold clockIndex at hp
  rw [h₁] at hp
  exact Prod.ext (Fin.ext h₁) (Fin.ext (Nat.add_left_cancel hp))

private def component (L : (Fin K → VectorD d) →L[ℝ] ℝ) (b : Fin K) :
    VectorD d →L[ℝ] ℝ := L.comp (ContinuousLinearMap.single ℝ (fun _ ↦ VectorD d) b)

private theorem component_sum (L : (Fin K → VectorD d) →L[ℝ] ℝ) (z : Fin K → VectorD d) :
    L z = ∑ b, component L b (z b) :=
  (ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin K ↦ VectorD d) L z).symm

omit [MeasurableSpace Ω] in
private theorem projection_sum (L : (Fin K → VectorD d) →L[ℝ] ℝ) (ω : Ω) :
    L (blockSums K n X ω) = ∑ p : Fin K × Fin n,
      (Real.sqrt n)⁻¹ * component L p.1 (X ω (clockIndex p)) := by
  rw [component_sum L,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [blockSums,map_smul,smul_eq_mul,map_sum,mul_sum]
  rfl

private theorem scalar_char_prod {I : Type} [Fintype I] [IsProbabilityMeasure μ]
    {Z : I → Ω → ℝ} (hi : iIndepFun Z μ) (hm : ∀ i, Measurable (Z i)) :
    charFun (μ.map (fun ω ↦ ∑ i, Z i ω)) (1:ℝ) =
      ∏ i, charFun (μ.map (Z i)) (1:ℝ) := by
  simpa only [Finset.prod_apply] using congrFun
    (hi.charFun_map_fun_sum_eq_prod (fun i ↦ (hm i).aemeasurable)) (1:ℝ)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem walk_char_product (h : WalkIID X μ) (n : ℕ)
    (L : (Fin K → VectorD d) →L[ℝ] ℝ) :
    charFun (μ.map (fun ω ↦ L (blockSums K n X ω))) (1:ℝ) =
      ∏ b, (charFun (μ.map (fun ω ↦
        (Real.sqrt n)⁻¹ * component L b (X ω 0))) (1:ℝ))^n := by
  let Z (p : Fin K × Fin n) (ω : Ω) :=
    (Real.sqrt n)⁻¹ * component L p.1 (X ω (clockIndex p))
  let T (b : Fin K) (v : VectorD d) := (Real.sqrt n)⁻¹ * component L b v
  have ht (b : Fin K) : Measurable (T b) :=
    (component L b).continuous.measurable.const_mul _
  have hi : iIndepFun Z μ :=
    (h.independent.precomp (clock_injective (K := K) (n := n))).comp (fun p ↦ T p.1) (fun p ↦ ht p.1)
  have hm (p : Fin K × Fin n) : Measurable (Z p) :=
    (ht p.1).comp ((measurable_pi_apply (clockIndex p)).comp h.measurable)
  have he : (fun ω ↦ L (blockSums K n X ω)) = fun ω ↦ ∑ p, Z p ω :=
    funext (projection_sum L)
  rw [he,scalar_char_prod hi hm,Fintype.prod_prod_type]
  refine prod_congr rfl fun b _ ↦ ?_
  have hmap (j : Fin n) : μ.map (Z (b,j)) = μ.map (fun ω ↦ T b (X ω 0)) :=
    ((h.identical (clockIndex (b,j))).comp (ht b)).map_eq.symm
  simp only [hmap,prod_const,card_univ,Fintype.card_fin,T]

private theorem limit_char_product (hy : ∀ b, Measurable (Y b))
    (hi : iIndepFun Y ν) (L : (Fin K → VectorD d) →L[ℝ] ℝ) :
    charFun (ν.map (fun ω ↦ L (fun b ↦ Y b ω))) (1:ℝ) =
      ∏ b, charFun (ν.map (fun ω ↦ component L b (Y b ω))) (1:ℝ) := by
  let Z (b : Fin K) (ω : Ω') := component L b (Y b ω)
  have he : (fun ω ↦ L (fun b ↦ Y b ω)) = fun ω ↦ ∑ b, Z b ω :=
    funext (fun ω ↦ component_sum L _)
  have hi' : iIndepFun Z ν :=
    hi.comp (fun b ↦ component L b) (fun b ↦ (component L b).continuous.measurable)
  rw [he]
  exact scalar_char_prod hi' (fun b ↦ (component L b).continuous.measurable.comp (hy b))

theorem WalkIID.block_clt (h : WalkIID X μ) (hy : ∀ b, Measurable (Y b))
    (hi : iIndepFun Y ν) (hg : ∀ b, MatchingGaussian X μ (Y b) ν) :
    TendstoInDistribution (fun n ↦ blockSums K n X) atTop
      (fun ω b ↦ Y b ω) (fun _ ↦ μ) ν := by
  refine distribution_of_linear_char (fun n ↦ blockSums_measurable K n h.measurable)
    (measurable_pi_iff.mpr hy) ?_
  intro L
  simp_rw [walk_char_product h _ L,limit_char_product hy hi L]
  exact tendsto_finsetProd _ (fun b _ ↦ h.projected_clt (hg b) (component L b))

#print axioms WalkIID.block_clt
end
end KiwiLean.P5d
