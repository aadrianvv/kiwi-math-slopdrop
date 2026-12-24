import KiwiLean.R404.ShortcutWeakBooleanLaw

/-! The encoded macroscopic state converges jointly with every finite vector of
weakly calibrated raw observations. The tests need not be continuous functions
of the state at a fixed mesh; no coupling or independence assumption is used. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology Classical BigOperators

namespace KiwiLean.R404
variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S] [PseudoMetricSpace S]

private theorem eventual_upper_with_sequential_test
    [OpensMeasurableSpace S] {ι : Type*} [Fintype ι]
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    {νn : ℕ → ProbabilityMeasure S} {ν : ProbabilityMeasure S} (hν : Tendsto νn atTop (𝓝 ν))
    (F : ℕ → X → S) (hLaw : ∀ n, MeasurePreserving (F n) (μ n) (νn n : Measure S))
    (E : ι → ℕ → Set X) (L : ι → Set S)
    (h : ∀ i, WeaklyCalibratedBit μ (ν : Measure S) F (E i) (L i))
    (A : ℕ → Set X) (B : Set S)
    (test : ∀ (k : ℕ → ℕ) (x : ℕ → X) (y : S), Tendsto k atTop atTop →
      Tendsto (fun n => F (k n) (x n)) atTop (𝓝 y) →
      (∀ n, x n ∈ A (k n)) →
      (∀ᶠ n in atTop, ∀ i, (x n ∈ E i (k n) ↔ y ∈ L i)) → y ∈ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (μ n).real (A n) < (ν : Measure S).real B + ε := by
  let d := (ε/4) / ((Fintype.card ι : ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hsum : (∑ _ : ι, d) ≤ ε/4 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have H : ((Fintype.card ι : ℝ)+1) * d = ε/4 := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (by positivity)
    rw [← H]
    exact mul_le_mul_of_nonneg_right (by linarith) hd.le
  choose Lplus Bad hIncl hGap hBad hUpper using (fun i => (h i).upper d hd)
  let V := ⋃ i, Lplus i \ L i
  let bad (n : ℕ) := ⋃ i, Bad i n
  let Good (n : ℕ) := A n \ bad n
  have hV : (ν : Measure S).real V ≤ ε/4 :=
    (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (fun i _ => hGap i)).trans hsum)
  have hBad' : ∀ᶠ n in atTop, (μ n).real (bad n) ≤ ε/4 := by
    filter_upwards [eventually_all.mpr hBad] with n hn
    exact (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (fun i _ => hn i)).trans hsum)
  have hSeq (k : ℕ → ℕ) (x : ℕ → X) (y : S) (hk : Tendsto k atTop atTop)
      (hx : Tendsto (fun n => F (k n) (x n)) atTop (𝓝 y))
      (hGood : ∀ n, x n ∈ Good (k n)) : y ∈ B ∪ V := by
    by_cases hV' : y ∈ V
    · exact Or.inr hV'
    · have hAgree (i : ι) : ∀ᶠ n in atTop, (x n ∈ E i (k n) ↔ y ∈ L i) := by
        by_cases hy : y ∈ L i
        · exact ((h i).lower k x y hk hx hy).mono (fun _ hn => iff_of_true hn hy)
        · have hy' : y ∉ Lplus i := fun hi => hV' (mem_iUnion.mpr ⟨i, hi, hy⟩)
          exact (hUpper i k x y hk hx hy').mono fun n hn =>
            iff_of_false (fun he => (hGood n).2 (mem_iUnion.mpr ⟨i, hn he⟩)) hy
      exact Or.inl (test k x y hk hx (fun n => (hGood n).1) (eventually_all.mpr hAgree))
  have hPort := eventually_measureReal_lt_of_closedStateTail μ hν F hLaw Good (B ∪ V) hSeq
    (show 0 < ε/4 by positivity)
  filter_upwards [hPort, hBad'] with n hn hnB
  have hU : (μ n).real (A n) ≤ (μ n).real (Good n) + (μ n).real (bad n) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases hb : x ∈ bad n
    · exact Or.inr hb
    · exact Or.inl ⟨hx, hb⟩
  have hVB := measureReal_union_le (μ := (ν : Measure S)) B V
  linarith only [hU, hVB, hV, hn, hnB, hε]


/-- Keep the measured state itself in the limit, not merely the marginal law of
the finite truth vector. All bits may be dependent on a common sample. -/
theorem tendsto_state_and_calibrated_bits
    [BorelSpace S] [SecondCountableTopology S] {ι : Type*} [Fintype ι]
    (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure S)
    (F : ℕ → X → S) (mF : ∀ n, Measurable (F n))
    (hν : Tendsto (fun n => (μ n).map (F n)) atTop (𝓝 ν))
    (b : ℕ → X → ι → Bool) (c : S → ι → Bool)
    (mb : ∀ n, Measurable (b n)) (mc : Measurable c)
    (h : ∀ i, WeaklyCalibratedBit (fun n => (μ n : Measure X)) (ν : Measure S) F
        (fun n => {x | b n x i = true}) {y | c y i = true}) :
    Tendsto (fun n => (μ n).map (fun x => (F n x, b n x))) atTop
      (𝓝 (ν.map (fun y => (y,c y)))) := by
  refine MeasureTheory.tendsto_of_forall_isClosed_limsup_real_le' (fun D hD => ?_)
  let A (n : ℕ) : Set X := (fun x => (F n x, b n x)) ⁻¹' D
  let B : Set S := (fun y => (y, c y)) ⁻¹' D
  have law (n : ℕ) : MeasurePreserving (F n) (μ n : Measure X) ((μ n).map (F n) : Measure S) :=
    ⟨mF n, rfl⟩
  have seqTest (k : ℕ → ℕ) (x : ℕ → X) (y : S) (_hk : Tendsto k atTop atTop)
      (hx : Tendsto (fun n => F (k n) (x n)) atTop (𝓝 y)) (inA : ∀ n, x n ∈ A (k n))
      (agree : ∀ᶠ n in atTop, ∀ i, (b (k n) (x n) i = true ↔ c y i = true)) : y ∈ B := by
    have same : ∀ᶠ n in atTop, b (k n) (x n) = c y :=
      agree.mono (fun _ hn => funext (fun i => Bool.eq_iff_iff.mpr (hn i)))
    change (y,c y) ∈ D
    apply hD.mem_of_tendsto (hx.prodMk_nhds (tendsto_const_nhds (x := c y)))
    filter_upwards [same] with n hn
    rw [← hn]
    exact inA n
  have upper {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, (μ n : Measure X).real (A n) <
        (ν : Measure S).real B + ε :=
    eventual_upper_with_sequential_test (fun n => (μ n : Measure X)) hν F law
      (fun i n => {x | b n x i = true}) (fun i => {y | c y i = true}) h A B seqTest hε
  have discreteEq (n : ℕ) : ((μ n).map (fun x => (F n x, b n x)) : Measure _).real D =
        (μ n : Measure X).real (A n) :=
    map_measureReal_apply ((mF n).prodMk (mb n)) hD.measurableSet
  have limitEq : (ν.map (fun y => (y,c y)) : Measure _).real D = (ν : Measure S).real B :=
    map_measureReal_apply (measurable_id.prodMk mc) hD.measurableSet
  simp only [discreteEq, limitEq]
  apply (limsup_le_iff
    ((isBoundedUnder_of ⟨0, fun _ => measureReal_nonneg⟩).isCoboundedUnder_le)
    (isBoundedUnder_of ⟨1, fun _ => measureReal_le_one⟩)).mpr
  intro u hu
  have e := upper (sub_pos.mpr hu)
  exact e.mono (fun _ hn => by linarith only [hn])

#print axioms tendsto_state_and_calibrated_bits
end KiwiLean.R404
end
