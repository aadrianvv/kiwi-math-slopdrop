import KiwiLean.P5d.NormalizedCoding

/-! Exact law of every prefix sum of independent, identically
distributed centered Gaussian letters; no divisibility of n into N
is required. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

variable {d n N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure (VectorD d)} {X : Ω → ℕ → VectorD d}

theorem CenteredLaw.char_scale (h : CenteredLaw μ) (L : VectorD d →L[ℝ] ℝ) (n : ℕ) :
    charFun ((μ.map (expand n d)).map L) (1:ℝ) = charFun (μ.map L) (1:ℝ) ^ n := by
  obtain ⟨v,hv⟩ := h L
  have he : L ∘ expand n d = (Real.sqrt n * ·) ∘ L := by
    funext x
    change L (Real.sqrt n • x) = Real.sqrt n * L x
    rw [map_smul,smul_eq_mul]
  rw [Measure.map_map L.continuous.measurable (expand n d).continuous.measurable,he,
    ← Measure.map_map (by fun_prop) L.continuous.measurable,hv,gaussianReal_map_const_mul,
    charFun_gaussianReal,charFun_gaussianReal,← Complex.exp_nat_mul]
  congr 1
  simp only [NNReal.coe_mul,NNReal.coe_mk,Real.sq_sqrt (Nat.cast_nonneg _),mul_zero]
  push_cast
  ring

omit [IsProbabilityMeasure P] in
theorem WordIID.partial_char (h : WordIID X P N) (hn : n ≤ N)
    (hl : ∀ i < N, P.map (fun ω ↦ X ω i) = μ) (L : VectorD d →L[ℝ] ℝ) :
    charFun ((P.map (fun ω ↦ walk (X ω) n)).map L) (1:ℝ) =
      charFun (μ.map L) (1:ℝ) ^ n := by
  let e (i : Fin n) : Fin N := ⟨i.val,i.isLt.trans_le hn⟩
  let Y (i : Fin n) (ω : Ω) := L (X ω i.val)
  have hi : iIndepFun Y P :=
    (h.independent.precomp (show Function.Injective e from
      fun _ _ he ↦ Fin.ext (congrArg (fun j : Fin N ↦ j.val) he))).comp (fun _ ↦ L)
        (fun _ ↦ L.continuous.measurable)
  have hm (i : ℕ) : Measurable (fun ω ↦ X ω i) := (measurable_pi_apply i).comp h.measurable
  have hw : Measurable (fun ω ↦ walk (X ω) n) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ hm i)
  have he : L ∘ (fun ω ↦ walk (X ω) n) = fun ω ↦ ∑ i, Y i ω := by
    funext ω
    rw [Function.comp_apply,walk,map_sum,← Fin.sum_univ_eq_sum_range]
  have hy (i : Fin n) : P.map (Y i) = μ.map L := by
    change P.map (L ∘ (fun ω ↦ X ω i.val)) = _
    rw [← Measure.map_map L.continuous.measurable (hm i.val),hl i.val (e i).isLt]
  rw [Measure.map_map L.continuous.measurable hw,he]
  have hm' (i : Fin n) : AEMeasurable (Y i) P :=
    (L.continuous.measurable.comp (hm i.val)).aemeasurable
  have hh := congrFun (hi.charFun_map_fun_sum_eq_prod hm') (1:ℝ)
  simpa only [Finset.prod_apply,hy,prod_const,card_univ,Fintype.card_fin] using hh

theorem WordIID.gaussian_partial (h : WordIID X P N) (hn : n ≤ N)
    (hl : ∀ i < N, P.map (fun ω ↦ X ω i) = μ) (hg : CenteredLaw μ) :
    P.map (fun ω ↦ walk (X ω) n) = μ.map (expand n d) := by
  let _ : IsGaussian μ := hg.gaussian
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    h.partial_char hn hl,hg.char_scale]

omit [IsProbabilityMeasure P] in
theorem BrownianMesh.grid_partial {B : ProbabilityMeasure (WalkPath d)}
    (hB : BrownianMesh X P B) (hN : 0 < N) (hn : n ≤ N) :
    (B : Measure (WalkPath d)).map (fun f ↦ walk (gridWord hN f) n) =
      (unitLaw B).map (fun x ↦ (Real.sqrt n / Real.sqrt N) • x) := by
  have hw := hB.grid_iid hN
  have hl (i : ℕ) (hi : i < N) :
      (B : Measure (WalkPath d)).map (fun f ↦ gridWord hN f i) =
      (unitLaw B).map (shrink N d) :=
    (hw.identical ⟨i,hi⟩ ⟨0,hN⟩).map_eq.trans (hB.grid_letter hN)
  rw [hw.gaussian_partial hn hl (hB.unit_centered.linear _),
    Measure.map_map (expand n d).continuous.measurable (shrink N d).continuous.measurable]
  refine congrArg (Measure.map · (unitLaw B)) ?_
  funext x
  change Real.sqrt n • (Real.sqrt N)⁻¹ • x = _
  rw [smul_smul,div_eq_mul_inv]

#print axioms WordIID.gaussian_partial
#print axioms BrownianMesh.grid_partial
end
end KiwiLean.P5d
