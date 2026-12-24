import KiwiLean.P4a.MovingCompose
import KiwiLean.P4a.BlockProduct

/-! The exact finite product law for unequal observation grids. -/
namespace KiwiLean.P4a.Moving

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {Z : ℝ → Ω → S} {g : S → ℝ}
    {ι : ℕ → Type} [∀ j, Countable (ι j)]

def prefixEvent (Z : ℝ → Ω → S) (g : S → ℝ)
    (q b : ∀ j, ι j → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ j : Fin n, ω ∈ block Z g (q j) (b j) (j:ℕ)}

theorem prefix_meas (hZ : ∀ s, Measurable (Z s)) (hg : Measurable g)
    (q b : ∀ j, ι j → ℝ) (n : ℕ) : MeasurableSet (prefixEvent Z g q b n) := by
  simp only [prefixEvent,ofPred_forall]
  exact MeasurableSet.iInter fun j : Fin n => block_meas hZ hg (q j) (b j) (j:ℕ)

omit [MeasurableSpace Ω] [MeasurableSpace S] [∀ j, Countable (ι j)] in
theorem prefix_zero (q b : ∀ j, ι j → ℝ) : prefixEvent Z g q b 0 = univ :=
  eq_univ_iff_forall.mpr fun _ j => Fin.elim0 j

omit [MeasurableSpace Ω] [MeasurableSpace S] [∀ j, Countable (ι j)] in
theorem prefix_succ (q b : ∀ j, ι j → ℝ) (n : ℕ) :
    prefixEvent Z g q b (n+1) = prefixEvent Z g q b n ∩ block Z g (q n) (b n) n := by
  ext ω
  change (∀ j : Fin (n+1), ω ∈ block Z g (q j) (b j) (j:ℕ)) ↔
    (∀ j : Fin n, ω ∈ block Z g (q j) (b j) (j:ℕ)) ∧ ω ∈ block Z g (q n) (b n) n
  exact ⟨fun h => ⟨fun j => h j.castSucc, h (Fin.last n)⟩,
    fun h j => Fin.lastCases h.2 h.1 j⟩

omit [MeasurableSpace Ω] in
theorem prior_prefix (hg : Measurable g) (q b : ∀ j, ι j → ℝ)
    (hq : ∀ j i, q j i ≤ 1) (n : ℕ) :
    ∃ W : Prior S → ℝ≥0∞, Measurable W ∧
      ∀ ω, W (prior Z n ω) = (prefixEvent Z g q b n).indicator (fun _ => 1) ω := by
  let r (j : Fin n) (i : ι j) : Iic (0 : ℝ) :=
    ⟨(j:ℕ)+q j i-n, mem_Iic.mpr (sub_nonpos.mpr
      (calc
        (j:ℕ)+q j i ≤ (j:ℕ)+1 := add_le_add_right (hq j i) _
        _ ≤ n := by exact_mod_cast j.isLt))⟩
  let A := {z : Prior S | ∀ (j : Fin n) i, g (z (r j i)) ≤ b j i}
  have hA : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
      measurableSet_le (hg.comp (measurable_pi_apply (r j i))) measurable_const
  refine ⟨A.indicator (fun _ => 1), measurable_const.indicator hA, fun ω => ?_⟩
  have he : prior Z n ω ∈ A ↔ ω ∈ prefixEvent Z g q b n := by
    have hr (j : Fin n) (i : ι j) : (n:ℝ) + (r j i : ℝ) = (j:ℕ) + q j i := by
      change (n:ℝ) + ((j:ℕ) + q j i - n) = _
      ring
    simp [A, prior, hr, prefixEvent, block]
  by_cases hw : ω ∈ prefixEvent Z g q b n
  · rw [indicator_of_mem (he.mpr hw),indicator_of_mem hw]
  · rw [indicator_of_notMem (mt he.mp hw),indicator_of_notMem hw]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [Add S] [MeasurableAdd₂ S]

theorem prefix_product (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ s, Measurable (Z s)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (q b : ∀ j, ι j → ℝ) (hq : ∀ j i, q j i ∈ Icc 0 1)
    (K : ℕ → S × S → ℝ) (T : ℕ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (hK : ∀ j, KernelAction μ (K j) (T j))
    (hp : ∀ j : ℕ, (P.restrict (block Z g (q j) (b j) j)).map
      (fun ω => (Z j ω,Z ((j:ℝ)+1) ω)) =
        (μ.prod μ).withDensity (fun p => ENNReal.ofReal (K j p))) :
    ∀ (n : ℕ) (f : Lp ℝ 2 μ), 0 ≤ f →
    (∫⁻ ω in prefixEvent Z g q b n, liftPos f (Z n ω) ∂P) =
      ∫⁻ x, liftPos (BlockProduct.product T n f) x ∂μ := by
  intro n
  induction n with
  | zero =>
    intro f _
    rw [prefix_zero, Measure.restrict_univ, BlockProduct.product]
    rw [Nat.cast_zero]
    change (∫⁻ ω, liftPos f (Z 0 ω) ∂P) = ∫⁻ x, liftPos f x ∂μ
    rw [← lintegral_map (liftPos_meas f) (hZ 0), (hl 0).map_eq]
  | succ n ih =>
    intro f hf
    obtain ⟨W,hW,he⟩ := prior_prefix (Z := Z) hg q b (fun j i => (hq j i).2) n
    have hw := priced hm hs hZ hl hg (q n) (b n) (fun i => (hq n i).1)
      (show (0:ℝ) ≤ 1 by norm_num) (hK n).meas n (hp n) (liftPos_meas f) hW
    have hrw (ρ : Measure Ω) (v : Ω → ℝ≥0∞) :
        (∫⁻ ω, W (prior Z n ω) * v ω ∂ρ) = ∫⁻ ω in prefixEvent Z g q b n, v ω ∂ρ := by
      rw [← lintegral_indicator (prefix_meas hZ hg q b n)]
      apply lintegral_congr
      intro ω
      rw [he]
      by_cases hw : ω ∈ prefixEvent Z g q b n
      · rw [indicator_of_mem hw,indicator_of_mem hw,one_mul]
      · rw [indicator_of_notMem hw,indicator_of_notMem hw,zero_mul]
    rw [hrw _ (fun ω => liftPos f (Z ((n:ℝ)+1) ω)),
        hrw _ (fun ω => price μ (K n) (liftPos f) (Z n ω)),
        Measure.restrict_restrict (prefix_meas hZ hg q b n), ← prefix_succ] at hw
    rw [Nat.cast_succ, hw,BlockProduct.product]
    change (∫⁻ ω in prefixEvent Z g q b n, price μ (K n) (liftPos f) (Z n ω) ∂P) =
      ∫⁻ x, liftPos (BlockProduct.product T n (T n f)) x ∂μ
    obtain ⟨hpos,hprice⟩ := (hK n).pos_price hf
    have hae : liftPos (T n f) =ᵐ[P.map (Z n)] price μ (K n) (liftPos f) := by
      rw [(hl n).map_eq]; exact hprice
    refine (lintegral_congr_ae (ae_restrict_of_ae
      (ae_of_ae_map (hl n).aemeasurable hae.symm))).trans (ih _ hpos)

#print axioms prefix_product
end
end KiwiLean.P4a.Moving
