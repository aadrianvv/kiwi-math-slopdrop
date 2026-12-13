module

public import KiwiLean.P5a.OffspringBand
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real

namespace KiwiLean.P5a

variable {Ω : Type*} {M : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ M} {a m n : ℕ}

/-- Each row is independent of the past. Its first 2m trees have the joint
generation law at distance a. Only these trees are needed before stopping. -/
structure FreshForestRows (μ : Measure Ω) (ℱ : Filtration ℕ M) (a m : ℕ)
    (R : ℕ → Ω → Fin (2*m) → ℕ) : Prop where
  adapted : ∀ j, Measurable[ℱ (j+1)] (R j)
  independent : ∀ j, Indep (ℱ j) (MeasurableSpace.comap (R j) inferInstance) μ
  mass : ∀ j x, (μ.map (R j)).real {x} = bandMass a (2*m) x

/-- Fluctuation of the reserved prefix. A prefix of length zero stops the row. -/
noncomputable def rowNoise (b : Fin (2*m+1)) (x : Fin (2*m) → ℕ) : ℝ :=
  ∑ i, if i.val < b.val then (x i - 1 : ℝ) else 0

variable {R : ℕ → Ω → Fin (2*m) → ℕ}

namespace FreshForestRows

variable (h : FreshForestRows μ ℱ a m R)

include h in
private theorem prefix_mgf (ha : 1 ≤ a) (j : ℕ) (b : Fin (2*m+1)) {u : ℝ}
    (hu : |u| ≤ 1 / (4 * a : ℝ)) :
    Integrable (fun ω => exp (u * rowNoise b (R j ω))) μ ∧
      (∫ ω, exp (u * rowNoise b (R j ω)) ∂μ) ≤ exp (32 * m * a * u ^ 2) := by
  let t := fun i : Fin (2*m) => if i.val < b.val then u else 0
  have ht : ∀ i, |t i| ≤ 1 / (4 * a : ℝ) := by
    intro i
    unfold t
    split
    · exact hu
    · rw [abs_zero]; positivity
  have ht₂ : ∑ i, t i ^ 2 ≤ (2 * m : ℝ) * u ^ 2 := by
    have hs : ∀ i, t i ^ 2 ≤ u ^ 2 := by
      intro i
      unfold t
      split <;> simp [sq_nonneg]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => hs i)
  let F := fun x : Fin (2*m) → ℕ => exp (u * rowNoise b x)
  have hF : Measurable F := measurable_of_countable _
  have hR := (h.adapted j).mono (ℱ.le _) le_rfl
  obtain ⟨s, hs, hb⟩ := offspring_weighted_mgf a (2*m) ha t ht
  have hs' : HasSum (fun x => (μ.map (R j)).real {x} * F x) s := by
    refine hs.congr_fun fun x => ?_
    simp only [h.mass, F, rowNoise, Finset.mul_sum, t, ite_mul, zero_mul, mul_ite, mul_zero]
  have hi : Integrable F (μ.map (R j)) := by
    rw [← Measure.sum_smul_dirac (μ.map (R j))]
    apply integrable_sum_dirac (fun _ => measure_ne_top _ _)
    simpa only [Real.norm_eq_abs, F, abs_of_pos (exp_pos _), measureReal_def] using hs'.summable
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hR.aemeasurable).mp hi, ?_⟩
  change (∫ ω, F (R j ω) ∂μ) ≤ _
  rw [← integral_map hR.aemeasurable hF.aestronglyMeasurable, integral_countable hi]
  simp only [smul_eq_mul, hs'.tsum_eq]
  exact hb.trans (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg (α := ℝ) a)]))

include h in
/-- MGF inequality tested against any integrable, nonnegative observable of the past.
The prefix size is allowed to depend on that past. -/
theorem predictable_mgf (ha : 1 ≤ a) {j : ℕ} {B : Ω → Fin (2*m+1)}
    (hB : Measurable[ℱ j] B) {H : Ω → ℝ} (hH : Measurable[ℱ j] H)
    (hi : Integrable H μ) (h₀ : ∀ ω, 0 ≤ H ω) {u : ℝ} (hu : |u| ≤ 1 / (4 * a : ℝ)) :
    Integrable (fun ω => H ω * exp (u * rowNoise (B ω) (R j ω))) μ ∧
      (∫ ω, H ω * exp (u * rowNoise (B ω) (R j ω)) ∂μ) ≤
        (∫ ω, H ω ∂μ) * exp (32 * m * a * u ^ 2) := by
  let I := fun b => {ω | B ω = b}
  let K := fun b => (I b).indicator H
  let G := fun b ω => exp (u * rowNoise b (R j ω))
  have hm : ∀ b, MeasurableSet[ℱ j] (I b) := fun b => hB (measurableSet_singleton b)
  have hk : ∀ b, Integrable (K b) μ := fun b => hi.indicator (ℱ.le j _ (hm b))
  have hk₀ : ∀ b ω, 0 ≤ K b ω :=
    fun _ _ => Set.indicator_nonneg (fun ω _ => h₀ ω) _
  have hg : ∀ b, Integrable (G b) μ := fun b => (h.prefix_mgf ha j b hu).1
  have hind : ∀ b, IndepFun (K b) (G b) μ := by
    intro b
    have hgm : Measurable[MeasurableSpace.comap (R j) inferInstance] (G b) :=
      (measurable_of_countable (fun x => exp (u * rowNoise b x))).comp (comap_measurable _)
    exact indep_of_indep_of_le (h.independent j) (hH.indicator (hm b)).comap_le hgm.comap_le
  have hkg : ∀ b, Integrable (K b * G b) μ :=
    fun b => (hind b).integrable_mul (hk b) (hg b)
  have he : (fun ω => H ω * exp (u * rowNoise (B ω) (R j ω))) =
      (fun ω => ∑ b, (K b * G b) ω) := by
    funext ω
    simp [K, G, I, Set.indicator_apply, ite_mul]
  have hke : (fun ω => ∑ b, K b ω) = H := by
    funext ω
    simp [K, I, Set.indicator_apply]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun b _ => hkg b), ?_⟩
  rw [integral_finsetSum _ (fun b _ => hkg b)]
  calc
    _ ≤ ∑ b, (∫ ω, K b ω ∂μ) * exp (32 * m * a * u ^ 2) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [(hind b).integral_mul_eq_mul_integral (hk b).aestronglyMeasurable
        (hg b).aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left (h.prefix_mgf ha j b hu).2 (integral_nonneg (hk₀ b))
    _ = _ := by
      rw [← Finset.sum_mul, ← integral_finsetSum _ (fun b _ => hk b), hke]

end FreshForestRows

/-- Ordered row fluctuations. Setting B j to zero on the event of a previous
failure is predictable, so the same formula covers the stopped process. -/
noncomputable def stoppedSum (R : ℕ → Ω → Fin (2*m) → ℕ)
    (B : ℕ → Ω → Fin (2*m+1)) (c : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, c j * rowNoise (B j ω) (R j ω)

namespace FreshForestRows

variable {B : ℕ → Ω → Fin (2*m+1)} {c : ℕ → ℝ}
    (h : FreshForestRows μ ℱ a m R)

include h in
theorem stopped_mgf (ha : 1 ≤ a) (hB : ∀ j < n, Measurable[ℱ j] (B j))
    (hc : ∀ j < n, |c j| ≤ 1) {u : ℝ} (hu : |u| ≤ 1 / (4 * a : ℝ)) :
    Integrable (fun ω => exp (u * stoppedSum R B c n ω)) μ ∧
      (∫ ω, exp (u * stoppedSum R B c n ω) ∂μ) ≤
        exp (32 * m * a * u ^ 2 * ∑ j ∈ Finset.range n, c j ^ 2) := by
  induction n with
  | zero => simp [stoppedSum]
  | succ n ih =>
    obtain ⟨hi, hle⟩ := ih (fun j hj => hB j (Nat.lt_succ_of_lt hj))
      (fun j hj => hc j (Nat.lt_succ_of_lt hj))
    have hm : Measurable[ℱ n] (fun ω => exp (u * stoppedSum R B c n ω)) := by
      apply Measurable.exp
      refine measurable_const.mul (Finset.measurable_fun_sum _ fun j hj => ?_)
      have hj' := Finset.mem_range.mp hj
      have hb := (hB j (Nat.lt_succ_of_lt hj')).mono (ℱ.mono hj'.le) le_rfl
      have hr := (h.adapted j).mono (ℱ.mono hj') le_rfl
      exact measurable_const.mul ((measurable_of_countable
        (fun z : Fin (2*m+1) × (Fin (2*m) → ℕ) => rowNoise z.1 z.2)).comp (hb.prodMk hr))
    have huc : |u * c n| ≤ 1 / (4 * a : ℝ) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hc n (Nat.lt_succ_self _))).trans hu
    obtain ⟨hi', hle'⟩ := h.predictable_mgf ha (hB n (Nat.lt_succ_self _)) hm hi
      (fun _ => (exp_pos _).le) huc
    have he : (fun ω => exp (u * stoppedSum R B c (n+1) ω)) =
        fun ω => exp (u * stoppedSum R B c n ω) *
          exp (u * c n * rowNoise (B n ω) (R n ω)) := by
      funext ω
      simp only [stoppedSum, Finset.sum_range_succ, mul_add, ← mul_assoc, exp_add]
    rw [he]
    refine ⟨hi', hle'.trans ((mul_le_mul_of_nonneg_right hle (exp_pos _).le).trans_eq ?_)⟩
    rw [← exp_add, Finset.sum_range_succ]
    ring_nf

include h in
private theorem chernoff (ha : 1 ≤ a) (hB : ∀ j < n, Measurable[ℱ j] (B j))
    (hc : ∀ j < n, |c j| ≤ 1) {u : ℝ} (hu : |u| ≤ 1 / (4 * a : ℝ)) (s : ℝ) :
    μ.real {ω | s ≤ u * stoppedSum R B c n ω} ≤
      exp (32 * m * a * u ^ 2 * (∑ j ∈ Finset.range n, c j ^ 2) - s) := by
  obtain ⟨hi, hle⟩ := h.stopped_mgf ha hB hc hu
  have hm := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun _ => (exp_pos _).le) hi (exp s)).trans hle
  simp only [exp_le_exp] at hm
  rwa [exp_sub, le_div_iff₀' (exp_pos _)]

include h in
/-- Two-sided tail without a restriction on the deviation t. The energy budget L
can depend on which endpoint of a profile is being estimated. -/
theorem stopped_tail (ha : 1 ≤ a) (hm : 0 < m)
    (hB : ∀ j < n, Measurable[ℱ j] (B j)) (hc : ∀ j < n, |c j| ≤ 1)
    {L t : ℝ} (hL : 0 < L) (he : ∑ j ∈ Finset.range n, c j ^ 2 ≤ L) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |stoppedSum R B c n ω|} ≤
      2 * exp (-min (t ^ 2 / (m * a * L)) (t / a) / 128) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  let v : ℝ := m * a * L
  have hv : 0 < v := by unfold v; positivity
  let u := min (t / v) (1 / (a : ℝ)) / 64
  have hu : 0 ≤ u := by unfold u; positivity
  have hu₁ : |u| ≤ 1 / (4 * a : ℝ) := by
    rw [abs_of_nonneg hu, show (1 : ℝ) / (4 * a : ℝ) = 1 / (a : ℝ) / 4 by field_simp]
    unfold u
    linarith [min_le_right (t / v) (1 / (a : ℝ)), show 0 ≤ 1 / (a : ℝ) by positivity]
  have hu₂ : 64 * u * v ≤ t := by
    apply (le_div_iff₀ hv).mp
    unfold u
    linarith [min_le_left (t / v) (1 / (a : ℝ))]
  have heq : min (t ^ 2 / v) (t / a) = 64 * u * t := by
    unfold u
    rw [mul_div_cancel₀ _ (by norm_num : (64 : ℝ) ≠ 0), min_mul_of_nonneg _ _ ht]
    congr 1 <;> ring
  have hupper : 32 * m * a * u ^ 2 * (∑ j ∈ Finset.range n, c j ^ 2) - u * t ≤
      -min (t ^ 2 / v) (t / a) / 128 := by
    rw [heq]
    have h₁ := mul_le_mul_of_nonneg_left hu₂ hu
    unfold v at h₁
    linarith only [h₁, mul_le_mul_of_nonneg_left he
      (show 0 ≤ 32 * m * a * u ^ 2 by positivity)]
  have hneg : |-u| ≤ 1 / (4 * a : ℝ) := by rwa [abs_neg]
  have hp := h.chernoff ha hB hc hu₁ (u*t)
  have hn := h.chernoff ha hB hc hneg (u*t)
  rw [neg_sq] at hn
  have hsum := (measureReal_union_le (μ := μ) _ _).trans (add_le_add hp hn)
  rw [two_mul]
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _))
    (hsum.trans (add_le_add (exp_le_exp.mpr hupper) (exp_le_exp.mpr hupper)))
  intro ω hω
  change t ≤ |stoppedSum R B c n ω| at hω
  rcases le_abs.mp hω with hp | hn
  · exact Or.inl (mul_le_mul_of_nonneg_left hp hu)
  · right
    rw [Set.mem_ofPred_eq, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hn hu

end FreshForestRows

variable {ι : Type*}

/-- Profiles may be chosen by examining the same rows used in the split.
The union bound is over deterministic candidate profiles. -/
theorem stopped_profile_union (h : FreshForestRows μ ℱ a m R) (ha : 1 ≤ a) (hm : 0 < m)
    (s : Finset ι) (B : ι → ℕ → Ω → Fin (2*m+1)) (c : ι → ℕ → ℝ)
    (hB : ∀ p ∈ s, ∀ j < n, Measurable[ℱ j] (B p j))
    (hc : ∀ p ∈ s, ∀ j < n, |c p j| ≤ 1)
    {L t : ℝ} (hL : 0 < L) (he : ∀ p ∈ s, ∑ j ∈ Finset.range n, c p j ^ 2 ≤ L)
    (ht : 0 ≤ t) :
    μ.real {ω | ∃ p ∈ s, t ≤ |stoppedSum R (B p) (c p) n ω|} ≤
      s.card * (2 * exp (-min (t ^ 2 / (m * a * L)) (t / a) / 128)) := by
  let E := fun p => {ω | t ≤ |stoppedSum R (B p) (c p) n ω|}
  have hsum := (measureReal_biUnion_finset_le (μ := μ) s E).trans
    (Finset.sum_le_card_nsmul s _ _ fun p hp =>
      h.stopped_tail ha hm (hB p hp) (hc p hp) hL (he p hp) ht)
  rw [nsmul_eq_mul] at hsum
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) hsum
  rintro ω ⟨p, hp, hω⟩
  exact Set.mem_iUnion₂.mpr ⟨p, hp, hω⟩

end KiwiLean.P5a
