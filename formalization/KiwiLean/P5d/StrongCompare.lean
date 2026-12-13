import KiwiLean.P5d.StrongCoupling
import KiwiLean.P5d.GapScore

/-! Local order robustness and the half-mean intersection argument.
No independence between the coupled paths is required. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section

section
variable {E Ω Ω' Λ : Type} [MeasurableSpace E] [Zero E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Ω'} {ρ : Measure Λ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {X : Ω → ℕ → E} {Y : Ω' → ℕ → E} {U V : Λ → ℕ → E}
    {F G : ℕ → (ℕ → E) → ℕ} {n : ℕ}

omit [Zero E] in
theorem WordScore.level (hf : WordScore F) (n : ℕ) (b : ℝ) :
    MeasurableSet {w | b ≤ (F n w:ℝ)} := by
  simpa only [Nat.ceil_le] using hf.measurable n ⌈b⌉₊

theorem WordScore.transfer_price (hf : WordScore F) (hg : WordScore G) (hx : WordIID X μ n)
    (hy : Measurable Y) (hp : 1 ≤ wordMean F X μ n)
    (hu : IdentDistrib U X ρ μ) (hv : IdentDistrib V Y ρ ν)
    {A : Set Λ} (ha : ρ.real A ≤ 1/8)
    (h : ∀ z ∉ A, F n (U z) ≤ G n (V z)) :
    wordMean F X μ n ≤ 16 * wordMean G Y ν n := by
  let b := wordMean F X μ n / 2
  have hh : 1/4 ≤ ρ.real {z | b ≤ (F n (U z):ℝ)} :=
    ((hf.restart hx).half_mean hp).trans_eq
      (congrArg ENNReal.toReal (hu.measure_mem_eq (hf.level n b))).symm
  have hsub : {z | b ≤ (F n (U z):ℝ)} ⊆ {z | b ≤ (G n (V z):ℝ)} ∪ A := by
    intro z hz
    by_cases hw : z ∈ A
    · exact Or.inr hw
    change b ≤ (F n (U z):ℝ) at hz
    exact Or.inl (show b ≤ (G n (V z):ℝ) from hz.trans (Nat.cast_le.mpr (h z hw)))
  have ht := hh.trans ((measureReal_mono hsub (measure_ne_top ρ _)).trans (measureReal_union_le _ _))
  have hl : 1/8 ≤ ν.real {ω | b ≤ (G n (Y ω):ℝ)} := by
    refine le_trans (b := ρ.real {z | b ≤ (G n (V z):ℝ)}) ?_
      (congrArg ENNReal.toReal (hv.measure_mem_eq (hg.level n b))).le
    linarith only [ht,ha]
  have hm : b * ν.real {ω | b ≤ (G n (Y ω):ℝ)} ≤ wordMean G Y ν n :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (fun _ ↦ Nat.cast_nonneg _))
      (hg.integrable hy n) b
  have hb : 0 ≤ b := by unfold b; linarith only [hp]
  have hv' := (mul_le_mul_of_nonneg_left hl hb).trans hm
  unfold b at hv'
  linarith only [hv']

end

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {d k m : ℕ} {X : Ω → ℕ → VectorD d} {S : Matrix (Fin d) (Fin d) ℝ}

theorem close_gap_scores {z : PairedWords d} (hk : 0 < k) (hz : z ∉ badPair d k) :
    gapScore (168*(k:ℝ)^2) (2^k) z.2 ≤ strictLis (2^k) z.1 ∧
    weakLis (2^k) z.1 ≤ gapScore (-(72*(k:ℝ)^2)) (2^k) z.2 := by
  have hp : 0 < (k:ℝ)^2 := by positivity
  have hd (i : ℕ) (hi : i < 2^k) (r : Fin d) :
      -(k:ℝ)^2 ≤ walk z.1 i r - walk z.2 i r ∧ walk z.1 i r - walk z.2 i r ≤ (k:ℝ)^2 := by
    apply abs_le.mp
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ r).trans (le_of_not_gt fun h ↦ hz ⟨i,hi,h⟩)
  constructor
  · obtain ⟨u,hu,hc,he⟩ := chain_attained (GapStep (168*(k:ℝ)^2)) (2^k) (walk z.2)
    refine he.symm.trans_le (le_optimum (P := Chain StrictStep (walk z.1)) hu ?_)
    intro i hi j hj hij r
    linarith only [hc _ hi _ hj hij r,(hd i (mem_range.mp (hu hi)) r).2,
      (hd j (mem_range.mp (hu hj)) r).1,hp]
  · obtain ⟨u,hu,hc,he⟩ := chain_attained (· ≤ ·) (2^k) (walk z.1)
    refine he.symm.trans_le (le_optimum
      (P := Chain (GapStep (-(72*(k:ℝ)^2))) (walk z.2)) hu ?_)
    intro i hi j hj hij r
    linarith only [hc _ hi _ hj hij r,(hd i (mem_range.mp (hu hi)) r).1,
      (hd j (mem_range.mp (hu hj)) r).2,hp]

theorem WalkIID.coupled_prices (h : WalkIID X (P : Measure Ω)) (hc : DyadicCoupling P X S) :
    ∀ᶠ k : ℕ in atTop,
      finiteGaussian S (gapScore (168*(k:ℝ)^2)) (2^k) ≤ 16 * expectedStrict P X (2^k) ∧
      expectedWeak P X (2^k) ≤ 16 * finiteGaussian S (gapScore (-(72*(k:ℝ)^2))) (2^k) := by
  filter_upwards [hc,eventually_gt_atTop 0] with k hq hk
  obtain ⟨Q,hQ,hbad⟩ := hq
  have hx : IdentDistrib Prod.fst X (Q : Measure (PairedWords d)) (P : Measure Ω) :=
    ⟨measurable_fst.aemeasurable,h.measurable.aemeasurable,hQ.1⟩
  have hy : IdentDistrib Prod.snd streamSteps (Q : Measure (PairedWords d))
      (streamLaw S : Measure (GaussianStream d)) :=
    ⟨measurable_snd.aemeasurable,(stream_iid S).measurable.aemeasurable,hQ.2⟩
  have hN : 0 < (2:ℕ)^k := by positivity
  have hf := gap_wordScore (168*(k:ℝ)^2) d
  have hg := gap_wordScore (-(72*(k:ℝ)^2)) d
  rw [finiteGaussian_stream S hf,finiteGaussian_stream S hg]
  exact ⟨hf.transfer_price (G := strictLis) (X := streamSteps) (Y := X)
      (U := Prod.snd) (V := Prod.fst)
      (strict_wordScore d) ((stream_iid S).word _) h.measurable
      (hf.mean_pos (stream_iid S).measurable (gap_pos _ hN)) hy hx hbad
      (fun _ hz ↦ (close_gap_scores hk hz).1),
    (weak_wordScore d).transfer_price (G := gapScore (-(72*(k:ℝ)^2)))
      (X := X) (Y := streamSteps) (U := Prod.fst) (V := Prod.snd) hg (h.word _) (stream_iid S).measurable
      ((weak_wordScore d).mean_pos h.measurable (weak_pos hN)) hx hy hbad
      (fun _ hz ↦ (close_gap_scores hk hz).2)⟩

private theorem scale_gap {g r : ℝ} (hr : 0 < r)
    {x y : ℕ → VectorD d} {N : ℕ} (h : ∀ i < N, y i = r • x i) :
    chainLength (GapStep g) N x = chainLength (GapStep (r*g)) N y := by
  have hc (u : Finset ℕ) (hu : u ⊆ range N) :
      Chain (GapStep g) x u ↔ Chain (GapStep (r*g)) y u := by
    have hh (i : ℕ) (hi : i ∈ u) (j : ℕ) (hj : j ∈ u) (a : Fin d) :
        y i a + r*g < y j a ↔ x i a + g < x j a := by
      rw [h i (mem_range.mp (hu hi)),h j (mem_range.mp (hu hj)),Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,← mul_add,mul_lt_mul_iff_right₀ hr]
    exact ⟨fun i' i hi j hj hij a ↦ (hh i hi j hj a).mpr (i' _ hi _ hj hij a),
      fun i' i hi j hj hij a ↦ (hh i hi j hj a).mp (i' _ hi _ hj hij a)⟩
  apply le_antisymm
  · obtain ⟨u,hu,hu',he⟩ := chain_attained (GapStep g) N x
    exact he.symm.trans_le (le_optimum hu ((hc u hu).mp hu'))
  · obtain ⟨u,hu,hu',he⟩ := chain_attained (GapStep (r*g)) N y
    exact he.symm.trans_le (le_optimum hu ((hc u hu).mpr hu'))

theorem finiteGaussian_gap (S : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (g : ℝ) :
    finiteGaussian S (gapScore g) (m+1) =
      gapMean (wiener S) m ((Real.sqrt (m+1:ℕ))⁻¹ * g) := by
  rw [finiteGaussian_path S (gap_wordScore g d)]
  apply integral_congr_ae
  filter_upwards [(wiener_spec S).start] with f hf
  change (gapScore g (m+1) (normalizedWord m f):ℝ) =
    (gapScore ((Real.sqrt (m+1:ℕ))⁻¹ * g) (m+1) (gridWord (Nat.succ_pos m) f):ℝ)
  apply Nat.cast_inj.mpr
  rw [grid_gap_score]
  exact scale_gap (by positivity) (fun _ hi ↦ normalized_node hf hi)

#print axioms WordScore.transfer_price
#print axioms close_gap_scores
#print axioms WalkIID.coupled_prices
#print axioms finiteGaussian_gap
end
end KiwiLean.P5d
