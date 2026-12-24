import KiwiLean.P5e.ConeConcat

/-! No conditioning on a coarse optimum. Charge the possibility of
an inadequate internal chain to *every* block before selecting any. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Finset KiwiLean.P5d KiwiLean.P5e.Squash
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {d m : ℕ} {X : Ω → ℕ → VectorD d} {K : Set (VectorD d)} {v : VectorD d}

theorem inner_score (K : Set (VectorD d)) : WordScore (lis (interior K)) :=
  score isOpen_interior.measurableSet

theorem shift_failure (K : Set (VectorD d)) (h : WalkIID X (P : Measure Ω)) (k m u : ℕ) :
    (P : Measure Ω).real {ω | lis (interior K) m (shiftWord k (X ω)) < u} =
    (P : Measure Ω).real {ω | lis (interior K) m (X ω) < u} := by
  have hm : Measurable (fun ω ↦ shiftWord k (X ω)) :=
    measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply (k+i)).comp h.measurable)
  have he (Y : Ω → ℕ → VectorD d) (hy : Measurable Y) :
      (P : Measure Ω).real {ω | lis (interior K) m (Y ω) < u} = 1 - (P : Measure Ω).real {ω | u ≤ lis (interior K) m (Y ω)} := by
    rw [show {ω | lis (interior K) m (Y ω) < u} = {ω | u ≤ lis (interior K) m (Y ω)}ᶜ by ext; simp]
    exact probReal_compl_eq_one_sub (((inner_score K).measurable m u).preimage hy)
  rw [he _ hm,he _ h.measurable,
    (inner_score K).window_law (h.word (k+m)) (le_refl (k+m)) u]

theorem strict_recurrence (hk : Pointed K) (hv : AdmitsUnit K v)
    (h : WalkIID X (P : Measure Ω)) {H p : ℝ} {N j R : ℕ}
    (hm : 0 < m)
    (hs : p ≤ (P : Measure Ω).real {ω | Blocks K v N (j*m) R H (X ω)}) :
    (p - (N:ℝ) * (3/4:ℝ)^j) * R * (meanLis (interior K) P X m / 2) ≤
      meanLis (interior K) P X (N*(j*m)) := by
  let t := meanLis (interior K) P X m / 2
  let u := ⌈t⌉₊
  let M := j*m
  let D (b : Fin N) := {ω | lis (interior K) M (shiftWord (M*b.val) (X ω)) < u}
  let A := {ω | R*u ≤ lis (interior K) (N*M) (X ω)}
  have hD (b : Fin N) : (P : Measure Ω).real (D b) ≤ (3/4:ℝ)^j := by
    have he : {ω | lis (interior K) M (X ω) < u} = {ω | (lis (interior K) M (X ω):ℝ) < t} :=
      Set.ext (fun _ ↦ Nat.lt_ceil)
    unfold D
    rw [shift_failure K h,he]
    exact lower_blocks h isOpen_interior.measurableSet hm j
  have hu : (P : Measure Ω).real (⋃ b : Fin N, D b) ≤ (N:ℝ) * (3/4:ℝ)^j := by
    refine (measureReal_iUnion_fintype_le D).trans ?_
    have hb := sum_le_sum (s := (univ : Finset (Fin N))) (fun b _ ↦ hD b)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hb
  have hsub : {ω | Blocks K v N M R H (X ω)} ⊆ A ∪ ⋃ b : Fin N, D b := by
    intro ω hw
    by_cases hbad : ω ∈ ⋃ b : Fin N, D b
    · exact Or.inr hbad
    refine Or.inl (separated_join (T := u) hk hv hw (fun b hb ↦ not_lt.mp ?_))
    exact fun hlt ↦ hbad (Set.mem_iUnion.mpr ⟨⟨b,hb⟩,hlt⟩)
  have hprob : p - (N:ℝ)*(3/4:ℝ)^j ≤ (P : Measure Ω).real A := by
    have hp := hs.trans ((measureReal_mono hsub (measure_ne_top (P : Measure Ω) _)).trans
      (measureReal_union_le _ _))
    linarith only [hu,hp]
  have hpos : 0 ≤ t := div_nonneg (zero_le_one.trans
    ((inner_score K).mean_pos (μ := (P : Measure Ω)) h.measurable (lis_pos (interior K) hm))) (by norm_num)
  calc
    _ ≤ (P : Measure Ω).real A * (R:ℝ) * t := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg _)) hpos
    _ ≤ (P : Measure Ω).real A * (R:ℝ) * (u:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) (mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))
    _ = ((R*u:ℕ):ℝ) * (P : Measure Ω).real A := by push_cast; ring
    _ ≤ _ := ((inner_score K).restart (h.word (N*M))).markov (R*u)

#print axioms strict_recurrence
end
end KiwiLean.P5e.KOrder