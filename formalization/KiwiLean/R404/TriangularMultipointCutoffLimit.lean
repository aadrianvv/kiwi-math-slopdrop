import KiwiLean.R404.TriangularMultipointLimitComparison

/-! R404 PROOF §3 (6), conditional on the explicit ordinary and
microscopic arm estimates and the actual macroscopic disk-test
limits. Both cutoff replacement powers and the bounded
normalization are proved in the preceding files. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology

namespace KiwiLean.R404.Triangular

private theorem exists_small_scaled_rpow {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (A D : ℝ) :
    ∃ r > 0, ∀ x : ℝ, 0 < x → x < r → A*(D*x)^s ≤ ε := by
  have hc : Continuous (fun x : ℝ => A*(D*x)^s) :=
    continuous_const.mul ((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr hs.le))
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨r,hr,fun x hx hxr => ?_⟩
  have H := h (show dist x 0 < r by simpa [Real.dist_eq,abs_of_pos hx] using hxr)
  simp only [Real.dist_eq,mul_zero,Real.zero_rpow hs.ne',sub_zero] at H
  exact (le_abs_self _).trans H.le

/-- Literal multipoint (6): one limit for every path with the same
limiting parameter and bounded microscopic rounding. The required
SHORTCUTS/GPS convergence concerns only the two fixed macroscopic
disk-event probabilities in `MultipointMacroDiskLimits`. -/
theorem nearCritical_multipoint_cutoff_eq6 {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {Kcut b₀ c C : ℝ} {q Karm : ℝ≥0}
    (hb₀ : 0 < b₀) (hc : 0 < c) (hC : 0 ≤ C)
    (hz0 : z o = 0) (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0 + b₀ < Kcut)
    (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ Karm)
    (microscopic : LocatedMicroscopicArmBound f b₀ c C)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm)
    (macroLimits : MultipointMacroDiskLimits f Kcut) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
        (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) := by
  obtain ⟨M,_,hBound⟩ := exists_eventually_bounded_scaledCutoff (Kcut := Kcut) f hb₀ hc hC hSep microscopic
  apply common_limit_of_approximation
  intro ε hε
  let m := Fintype.card ι
  have hε₄ : 0 < ε/4 := by positivity
  have hPow : 0 < (3/4 : ℝ) := by norm_num
  have hhalf : 0 < (1/2 : ℝ) := by norm_num
  obtain ⟨r₁,hr₁,hr₁'⟩ := exists_small_scaled_rpow hPow hhalf C 1
  obtain ⟨r₂,hr₂,hr₂'⟩ := exists_small_scaled_rpow hPow hhalf (((2 : ℝ)^m-1)*C) 1
  obtain ⟨r₃,hr₃,hr₃'⟩ := exists_small_scaled_rpow hPow hε₄ (2*M*((2 : ℝ)^m-1)*C) 1
  let B₀ := min b₀ (min r₁ (min r₂ r₃))
  have hB₀ : 0 < B₀ := lt_min hb₀ (lt_min hr₁ (lt_min hr₂ hr₃))
  obtain ⟨b,hb,hbGood⟩ := macroLimits B₀ hB₀
  have hb₁ : b < b₀ := hb.2.trans_le (min_le_left _ _)
  have heHalf : C*b^(3/4 : ℝ) ≤ 1/2 := by
    simpa only [one_mul] using hr₁' b hb.1 (hb.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have heProd : armProductError m (C*b^(3/4 : ℝ)) ≤ 1/2 := by
    simpa only [armProductError,one_mul,mul_assoc] using hr₂' b hb.1
      (hb.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have heNorm : 2*M*armProductError m (C*b^(3/4 : ℝ)) ≤ ε/4 := by
    simpa only [armProductError,one_mul,mul_assoc] using hr₃' b hb.1
      (hb.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let N := criticalArmNormalizer m c b
  have hN : 0 < N := pow_pos (div_pos hc (Real.rpow_pos_of_pos hb.1 _)) _
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq₁' : (q : ℝ) < 1 := by exact_mod_cast hq₁
  obtain ⟨r₄,hr₄,hr₄'⟩ := exists_small_scaled_rpow (cutoffReplacementPower_pos hq' hq₁') hε₄
    (N*((m : ℝ)*(1-(q : ℝ))⁻¹)) (200/b)
  obtain ⟨δ,hδ,hδGood⟩ := hbGood (min r₄ (b/200)) (lt_min hr₄ (div_pos hb.1 (by norm_num)))
  have hδb : 200*δ ≤ b := by
    have H := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 200)).mp (hδ.2.trans_le (min_le_right _ _))
    linarith only [H]
  have hFirst : N*firstDiskReplacementError m (q : ℝ) b δ ≤ ε/4 := by
    have H := hr₄' δ hδ.1 (hδ.2.trans_le (min_le_left _ _))
    rw [show 200/b*δ = 200*δ/b by ring] at H
    simpa only [firstDiskReplacementError,mul_assoc] using H
  obtain ⟨r₅,hr₅,hr₅'⟩ := exists_small_scaled_rpow (insideOutErrorExponent_pos hq hq₁ hK) hε₄
    (N*((m : ℝ)*(1-insideOutGain q q Karm)⁻¹)) (136/δ)
  obtain ⟨ν,hν,hGood⟩ := hδGood (min r₅ (δ/136)) (lt_min hr₅ (div_pos hδ.1 (by norm_num)))
  have hνδ : 136*ν ≤ δ := by
    have H := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 136)).mp (hν.2.trans_le (min_le_right _ _))
    linarith only [H]
  have hSecond : N*secondDiskReplacementError m q Karm δ ν ≤ ε/4 := by
    have H := hr₅' ν hν.1 (hν.2.trans_le (min_le_left _ _))
    rw [show 136/δ*ν = 136*ν/δ by ring] at H
    simpa only [secondDiskReplacementError,mul_assoc] using H
  obtain ⟨a,ha⟩ := GoodMultipointDiskRadii.conditional_limit hGood
  refine ⟨N*a,fun j => ?_⟩
  have hT := (Metric.tendsto_nhds.mp ((ha j).const_mul N)) (ε/4) hε₄
  have hRel := eventual_normalizer_error hb.1 hb₁ hc hC hSep
    (heHalf.trans (by norm_num)) heProd microscopic hBound j
  have hRepl := eventual_multipoint_cutoff_replacements hν.1 hνδ hδb hb₁ hz0 hSep hFar hq hq₁ hK
    (heHalf.trans_lt (by norm_num)) microscopic ordinary j
  filter_upwards [hT,hRel,hRepl] with R hMacro hNorm ⟨hFirstR,hSecondR⟩
  let μ := siteLaw ((f j).p R)
  let x := (f j).points R
  let H := euclideanJointCutoff R Kcut x
  let A := jointLocatedPointArms R x z b
  let P := euclideanProxyEvent R δ Kcut z o
  let E := jointLocatedDiskArms R ν b z
  have h₀ : |scaledCutoffMass ((f j).p R) R Kcut x - N*(μ[|A]).real H| ≤ ε/4 :=
    hNorm.trans heNorm
  have h₁ : |N*(μ[|A]).real H - N*(μ[|A]).real P| ≤ ε/4 := by
    rw [← mul_sub,abs_mul,abs_of_pos hN]
    exact (mul_le_mul_of_nonneg_left hFirstR hN.le).trans hFirst
  have h₂ : |N*(μ[|A]).real P - N*(μ[|E]).real P| ≤ ε/4 := by
    rw [← mul_sub,abs_mul,abs_of_pos hN]
    exact (mul_le_mul_of_nonneg_left hSecondR hN.le).trans hSecond
  have h₃ : |N*(μ[|E]).real P - N*a| < ε/4 := by
    simpa only [Real.dist_eq] using hMacro
  change |scaledCutoffMass ((f j).p R) R Kcut x - N*a| ≤ ε
  have s₁ := abs_sub_le (scaledCutoffMass ((f j).p R) R Kcut x) (N*(μ[|A]).real H) (N*a)
  have s₂ := abs_sub_le (N*(μ[|A]).real H) (N*(μ[|A]).real P) (N*a)
  have s₃ := abs_sub_le (N*(μ[|A]).real P) (N*(μ[|E]).real P) (N*a)
  linarith only [h₀,h₁,h₂,h₃,s₁,s₂,s₃]

#print axioms nearCritical_multipoint_cutoff_eq6

end KiwiLean.R404.Triangular
