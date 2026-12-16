import KiwiLean.R398.LabeledSubcoupling

/-! Finite adaptive coupling: a successful subcoupling can be put
aside, and the two residual marginals are disintegrated into finer
record-conditioned laws. At each step the failure is reduced by the
same factor. No independence of the earlier success indicators is
assumed or used. -/

namespace KiwiLean.R398

open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Subcouples (μ : Measure X) (ν : Measure Y) (bad : Set (X×Y)) where
  law : Measure (X×Y)
  finite : IsFiniteMeasure law
  left : law.map Prod.fst ≤ μ
  right : law.map Prod.snd ≤ ν
  null : law bad = 0

attribute [instance] Subcouples.finite

def Subcouples.zero (μ : Measure X) (ν : Measure Y) (bad : Set (X×Y)) : Subcouples μ ν bad :=
  ⟨0,inferInstance,by simp only [Measure.map_zero]; exact bot_le,
    by simp only [Measure.map_zero]; exact bot_le,rfl⟩

theorem Subcouples.univ_le_left {μ : Measure X} {ν : Measure Y} {bad : Set (X×Y)}
    (J : Subcouples μ ν bad) : J.law univ ≤ μ univ := by
  have hh := J.left univ
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at hh

/-- Finite disintegration into record laws. Zero-weight branches do
not require a probability law (and are never selected). -/
structure RecordMixture {Z : Type*} [MeasurableSpace Z] (admissible : Measure Z → Prop) where
  index : Type
  finite : Fintype index
  weight : index → ℝ≥0∞
  law : index → Measure Z
  probability : ∀ i, weight i ≠ 0 → IsProbabilityMeasure (law i)
  valid : ∀ i, weight i ≠ 0 → admissible (law i)

attribute [instance] RecordMixture.finite

namespace RecordMixture

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z → Prop}

def combine (M : RecordMixture P) : Measure Z :=
  Measure.sum (fun i => M.weight i • M.law i)

theorem combine_apply (M : RecordMixture P) {S : Set Z} (mS : MeasurableSet S) :
    M.combine S = ∑ i, M.weight i * M.law i S := by
  rw [combine,Measure.sum_apply _ mS,tsum_fintype]
  simp only [Measure.smul_apply,smul_eq_mul]

theorem combine_univ (M : RecordMixture P) :
    M.combine univ = ∑ i, M.weight i := by
  rw [M.combine_apply MeasurableSet.univ]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : M.weight i = 0
  · simp [h]
  · let : IsProbabilityMeasure (M.law i) := M.probability i h
    rw [measure_univ,mul_one]

end RecordMixture

/-- The subcoupled mass succeeds, and the unmatched marginal laws
retain a finite disintegration into finer admissible records. -/
structure RecordStep (μ : Measure X) (ν : Measure Y) (bad : Set (X×Y))
    (P : Measure X → Prop) (Q : Measure Y → Prop) where
  matched : Subcouples μ ν bad
  left : RecordMixture P
  right : RecordMixture Q
  left_eq : matched.law.map Prod.fst + left.combine = μ
  right_eq : matched.law.map Prod.snd + right.combine = ν

namespace RecordStep

variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {bad : Set (X×Y)} {P : Measure X → Prop} {Q : Measure Y → Prop}

omit [IsProbabilityMeasure ν] in
theorem left_mass (s : RecordStep μ ν bad P Q) :
    s.left.combine univ = 1 - s.matched.law univ := by
  have h := congrArg (fun (m : Measure X) => m univ) s.left_eq
  rw [Measure.add_apply,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ (μ := μ)] at h
  rw [← h,add_comm,ENNReal.add_sub_cancel_right (measure_ne_top s.matched.law _)]

omit [IsProbabilityMeasure μ] in
theorem right_mass (s : RecordStep μ ν bad P Q) :
    s.right.combine univ = 1 - s.matched.law univ := by
  have h := congrArg (fun (m : Measure Y) => m univ) s.right_eq
  rw [Measure.add_apply,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,measure_univ (μ := ν)] at h
  rw [← h,add_comm,ENNReal.add_sub_cancel_right (measure_ne_top s.matched.law _)]

/-- Splice the next couplings into the two unmatched record mixtures.
The residual masses have equal total `1-m`, and the branch pairs are
sampled with weights `left_i * right_j / (1-m)`. -/
theorem append (s : RecordStep μ ν bad P Q) (mBad : MeasurableSet bad)
    {b : ℝ} (hb : 0 ≤ b)
    (next : ∀ i j, s.left.weight i ≠ 0 → s.right.weight j ≠ 0 →
      ∃ H : Subcouples (s.left.law i) (s.right.law j) bad, b ≤ H.law.real univ) :
    ∃ K : Subcouples μ ν bad,
      s.matched.law.real univ + (1-s.matched.law.real univ)*b ≤ K.law.real univ := by
  let m := 1-s.matched.law univ
  have mm : m ≤ 1 := tsub_le_self
  have mf : m ≠ ∞ := ne_of_lt (mm.trans_lt ENNReal.one_lt_top)
  have he : m.toReal = 1-s.matched.law.real univ := by
    unfold m
    rw [ENNReal.toReal_sub_of_le,ENNReal.toReal_one,← measureReal_def]
    simpa using s.matched.univ_le_left
    exact ENNReal.one_ne_top
  by_cases mz : m = 0
  · rw [mz,ENNReal.toReal_zero] at he
    exact ⟨s.matched,by rw [← he,zero_mul,add_zero]⟩
  let a := s.left.weight
  let d := s.right.weight
  have sa : ∑ i, a i = m := (s.left.combine_univ).symm.trans s.left_mass
  have sd : ∑ j, d j = m := (s.right.combine_univ).symm.trans s.right_mass
  have chooseH (ij : s.left.index×s.right.index) :
      ∃ H : Subcouples (s.left.law ij.1) (s.right.law ij.2) bad,
        a ij.1 ≠ 0 → d ij.2 ≠ 0 → b ≤ H.law.real univ := by
    by_cases h : a ij.1 ≠ 0 ∧ d ij.2 ≠ 0
    · obtain ⟨H,hH⟩ := next _ _ h.1 h.2
      exact ⟨H,fun _ _ => hH⟩
    · exact ⟨Subcouples.zero _ _ _,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose H hH using chooseH
  let c : s.left.index → s.right.index → ℝ≥0∞ := fun i j => a i * (d j * m⁻¹)
  have sumRow (i : s.left.index) : ∑ j, c i j = a i := by
    simp only [c,← Finset.mul_sum,← Finset.sum_mul,sd,ENNReal.mul_inv_cancel mz mf,mul_one]
  have sumCol (j : s.right.index) : ∑ i, c i j = d j := by
    simp only [c,← Finset.sum_mul,sa]
    rw [mul_comm (d j),← mul_assoc,ENNReal.mul_inv_cancel mz mf,one_mul]
  let R : Measure (X×Y) := Measure.sum (fun ij : s.left.index×s.right.index =>
    c ij.1 ij.2 • (H ij).law)
  have hleft : R.map Prod.fst ≤ s.left.combine := by
    unfold R
    rw [Measure.map_sum measurable_fst.aemeasurable]
    apply Measure.le_iff.mpr
    intro S mS
    rw [Measure.sum_apply _ mS,tsum_fintype,s.left.combine_apply mS,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    change (∑ j, ((c i j • (H (i,j)).law).map Prod.fst) S) ≤ a i * s.left.law i S
    rw [← sumRow i,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.smul_apply,smul_eq_mul]
    gcongr
    exact (H (i,j)).left
  have hright : R.map Prod.snd ≤ s.right.combine := by
    unfold R
    rw [Measure.map_sum measurable_snd.aemeasurable]
    apply Measure.le_iff.mpr
    intro S mS
    rw [Measure.sum_apply _ mS,tsum_fintype,s.right.combine_apply mS,Fintype.sum_prod_type_right]
    apply Finset.sum_le_sum
    intro j _
    change (∑ i, ((c i j • (H (i,j)).law).map Prod.snd) S) ≤ d j * s.right.law j S
    rw [← sumCol j,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.smul_apply,smul_eq_mul]
    gcongr
    exact (H (i,j)).right
  have hmass_le : R univ ≤ m := by
    have hh := hleft univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,s.left_mass] at hh
  let : IsFiniteMeasure R := ⟨hmass_le.trans_lt (lt_top_iff_ne_top.mpr mf)⟩
  have hmass_ge : m * ENNReal.ofReal b ≤ R univ := by
    unfold R
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,Fintype.sum_prod_type,← sa,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← sumRow i,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [Measure.smul_apply,smul_eq_mul]
    by_cases ha : a i = 0
    · simp [c,ha]
    by_cases hd : d j = 0
    · simp [c,hd]
    gcongr
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (hH (i,j) ha hd)
  have hreal := ENNReal.toReal_mono (measure_ne_top R univ) hmass_ge
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb,he,← measureReal_def] at hreal
  have hnull : R bad = 0 := by
    unfold R
    rw [Measure.sum_apply _ mBad]
    exact ENNReal.tsum_eq_zero.mpr (fun ij => by simp [(H ij).null])
  let K : Subcouples μ ν bad := ⟨s.matched.law + R,inferInstance,
    by rw [Measure.map_add _ _ measurable_fst]; exact (add_le_add le_rfl hleft).trans_eq s.left_eq,
    by rw [Measure.map_add _ _ measurable_snd]; exact (add_le_add le_rfl hright).trans_eq s.right_eq,
    by rw [Measure.add_apply,s.matched.null,hnull,zero_add]⟩
  refine ⟨K,?_⟩
  change _ ≤ (s.matched.law+R).real univ
  conv_rhs => rw [measureReal_def,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def,← measureReal_def]
  exact add_le_add le_rfl hreal

end RecordStep

/-- Any finite succession of fresh-record steps with a common success
probability at least `1-q` has unmatched mass at most `q^n`. -/
theorem subcouple_over_records {bad : Set (X×Y)} (mBad : MeasurableSet bad)
    {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) {N : ℕ}
    (P : ℕ → Measure X → Prop) (Q : ℕ → Measure Y → Prop)
    (step : ∀ k < N, ∀ {μ : Measure X} {ν : Measure Y},
      IsProbabilityMeasure μ → IsProbabilityMeasure ν → P (k+1) μ → Q (k+1) ν →
      ∃ s : RecordStep μ ν bad (P k) (Q k), 1-q ≤ s.matched.law.real univ) :
    ∀ n ≤ N, ∀ {μ : Measure X} {ν : Measure Y},
      IsProbabilityMeasure μ → IsProbabilityMeasure ν → P n μ → Q n ν →
      ∃ J : Subcouples μ ν bad, 1-q^n ≤ J.law.real univ := by
  intro n
  induction n with
  | zero =>
    intro _ μ ν _ _ _ _
    exact ⟨Subcouples.zero _ _ _,by simp [Subcouples.zero,measureReal_def]⟩
  | succ k ih =>
    intro kn μ ν pμ pν hμ hν
    let := pμ
    let := pν
    obtain ⟨s,hs⟩ := step k (by omega) pμ pν hμ hν
    obtain ⟨J,hJ⟩ := s.append mBad
      (sub_nonneg.mpr (pow_le_one₀ q0 q1)) (b := 1-q^k)
      (fun i j hi hj => ih (by omega) (s.left.probability i hi) (s.right.probability j hj)
        (s.left.valid i hi) (s.right.valid j hj))
    refine ⟨J,?_⟩
    calc
      _ = 1-q*q^k := by rw [pow_succ,mul_comm (q^k)]
      _ ≤ 1-(1-s.matched.law.real univ)*q^k := by
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg q0 _)) _
      _ = s.matched.law.real univ + (1-s.matched.law.real univ)*(1-q^k) := by ring
      _ ≤ _ := hJ

end
end KiwiLean.R398
