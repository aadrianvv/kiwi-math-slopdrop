import KiwiLean.P5d.GapCertificate
import KiwiLean.P5d.FiniteGaussian

/-! An upper price for a successful grid certificate. Use the
certificate at a fixed width before passing to the fine-scale limit;
there is no need for a quantitative invariance principle. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real Finset
noncomputable section

variable {d k m K : ℕ} {u : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

private theorem upper_one (hB : BrownianMesh X (P : Measure Ω) B) :
    gamma B ≤ 1 := by
  apply le_of_tendsto hB.exponent
  filter_upwards [eventually_gt_atTop 0] with k hk
  have ha : a B k ≤ (2:ℝ)^k := by
    have hc : a B k ≤ ∫ _ : WalkPath d, ((2^k:ℕ):ℝ) ∂(B : Measure (WalkPath d)) :=
      integral_mono (count_integrable _ (count_le _) (fun j ↦ (count_closed _ j).measurableSet))
        (integrable_const _) (fun f ↦ Nat.cast_le.mpr (count_le _ f))
    simpa only [integral_const,probReal_univ,one_smul,Nat.cast_pow,Nat.cast_ofNat] using hc
  apply (div_le_iff₀ (Nat.cast_pos.mpr hk : 0 < (k:ℝ))).mpr
  rw [one_mul]
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (zero_lt_one.trans_le (a_ge_one B k)) ha
  rwa [logb_pow,logb_self_eq_one (by norm_num),mul_one] at hl

private theorem certificate_le (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) {c : ℝ}
    (hc : Certified B (traceVariance X (P : Measure Ω)) c) : c ≤ gamma B := by
  by_contra! hlt
  have hle (n : ℕ) : expectedStrict P X (2^n) ≤ b P X n :=
    integral_mono (h.strict_integrable _) (h.weak_integrable _)
      (fun ω ↦ Nat.cast_le.mpr (strict_le_weak _ _))
  have hu := (h.weak_rate hB).mono (t := fun n ↦ expectedStrict P X (2^n))
    (fun _ ↦ h.strict_mean_pos _ (by positivity)) hle
  obtain ⟨n,hl,hr⟩ := ((h.certified_rate hB hc).and (hu _ hlt)).exists
  exact hl.not_ge hr.le

theorem WalkIID.certificate_price (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hk : 0 < k) (hm : m+1 = 2^k) (hK : 0 < K) (hu : 0 < u)
    (hv : 2*traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1)*u^2)
    (hg : 1/16 + ((m:ℝ)+1)*(3/4:ℝ)^(4*k) < gapSurplus B m K u) :
    logb 2 ((1/16:ℝ)*K/2) ≤ gamma B*k + logb 2 k + 3 := by
  let w := k + 2 + Nat.clog 2 k
  have hw : 0 < w := by unfold w; omega
  have hsize : (m+1)*(4*k) ≤ 2^w := by
    unfold w
    rw [hm,pow_add,pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (Nat.le_pow_clog (by decide : 1 < 2) k))
  have hi : logb 2 ((1/16:ℝ)*K/2)/w ≤ gamma B := by
    by_contra! ht
    obtain ⟨c,hc,hc'⟩ := exists_between ht
    exact hc.not_ge (certificate_le h hB ⟨m,K,4*k,w,u,1/16,hK,by positivity,hw,
      hu,by norm_num,hsize,hv,hg,hc'⟩)
  have he : Nat.clog 2 k = ⌈logb 2 k⌉₊ := by
    simpa using (Real.natCeil_logb_natCast 2 k).symm
  have hh : (Nat.clog 2 k:ℝ) ≤ logb 2 k + 1 := by
    rw [he]
    exact (Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ) < 2)
      (show (1:ℝ) ≤ k by exact_mod_cast hk))).le
  refine ((div_le_iff₀ (Nat.cast_pos.mpr hw : 0 < (w:ℝ))).mp hi).trans ?_
  have hle := mul_le_mul_of_nonneg_right (upper_one hB)
    (by positivity : 0 ≤ (2:ℝ)+Nat.clog 2 k)
  unfold w
  push_cast
  linarith only [hle,hh]

private theorem mesh_strict {f : WalkPath d} (hf : f 0 = 0) (hu : 0 < u)
    (hg : meshSample m f ∈ meshGap m K (14*u)) :
    K ≤ strictLis (m+1) (normalizedWord m f) := by
  obtain ⟨s,hs,hc,he⟩ := chain_attained (GapStep (14*u)) (m+1) (extendWord (meshSample m f))
  have hk : K ≤ s.card := by rw [he]; exact hg
  refine hk.trans (le_optimum (P := Chain StrictStep (walk (normalizedWord m f))) hs ?_)
  intro i hi j hj hij l
  have ht := hc i hi j hj hij l
  rw [normalized_node hf (mem_range.mp (hs hi)),normalized_node hf (mem_range.mp (hs hj))] at ht
  let r := (Real.sqrt (m+1:ℕ))⁻¹
  change r * walk (normalizedWord m f) i l + 14*u < r * walk (normalizedWord m f) j l at ht
  exact lt_of_mul_lt_mul_left ((lt_add_of_pos_right _ (by positivity : 0 < 14*u)).trans ht)
    (by unfold r; positivity)

theorem finiteGaussian_lower (hu : 0 < u) (hg : 1/16 < gapSurplus (wiener S) m K u) :
    (1/16:ℝ)*K ≤ finiteGaussian S strictLis (m+1) := by
  let μ := (wiener S : Measure (WalkPath d))
  let E := meshSample (d := d) m ⁻¹' meshGap m K (14*u)
  have hm : MeasurableSet E := (meshGap_open _ _ _).measurableSet.preimage
    (meshSample_continuous m).measurable
  have he : 1/16 ≤ μ.real E := by
    unfold gapSurplus at hg
    rw [meshLaw_real _ _ (meshGap_open _ _ _).measurableSet] at hg
    exact hg.le.trans (sub_le_self _ (mul_nonneg (by norm_num) measureReal_nonneg))
  rw [finiteGaussian_path S (strict_wordScore d)]
  apply le_trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg K))
  have hx : μ.real E * (K:ℝ) = ∫ f, E.indicator (fun _ ↦ (K:ℝ)) f ∂μ := by
    rw [integral_indicator_const _ hm,smul_eq_mul]
  rw [hx]
  apply integral_mono_ae ((integrable_const _).indicator hm)
    ((strict_wordScore d).integrable (normalizedWord_measurable m) (m+1))
  filter_upwards [(wiener_spec S).start] with f hf
  by_cases h : f ∈ E
  · rw [Set.indicator_of_mem h]
    exact Nat.cast_le.mpr (mesh_strict hf hu h)
  rw [Set.indicator_of_notMem h]
  exact Nat.cast_nonneg _

#print axioms WalkIID.certificate_price
#print axioms finiteGaussian_lower
end
end KiwiLean.P5d
