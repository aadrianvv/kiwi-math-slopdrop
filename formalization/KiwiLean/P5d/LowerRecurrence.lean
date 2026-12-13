import KiwiLean.P5d.Concatenate

/-! Strict lower recurrence with no conditioning on a coarse optimum.
The only geometric input is the probability of separated block starts
and simultaneous control of within-block displacements. -/
namespace KiwiLean.P5d
open MeasureTheory Finset
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m : ℕ} {X : Ω → ℕ → VectorD d}

theorem WalkIID.shift_failure (h : WalkIID X μ) (k m u : ℕ) :
    μ.real {ω | strictLis m (shiftWord k (X ω)) < u} =
    μ.real {ω | strictLis m (X ω) < u} := by
  have hm : Measurable (fun ω ↦ shiftWord k (X ω)) :=
    measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply (k+i)).comp h.measurable)
  have he (Y : Ω → ℕ → VectorD d) (hy : Measurable Y) :
      μ.real {ω | strictLis m (Y ω) < u} = 1 - μ.real {ω | u ≤ strictLis m (Y ω)} := by
    rw [show {ω | strictLis m (Y ω) < u} = {ω | u ≤ strictLis m (Y ω)}ᶜ by ext; simp]
    exact probReal_compl_eq_one_sub (((strict_wordScore d).measurable m u).preimage hy)
  rw [he _ hm,he _ h.measurable,
    (strict_wordScore d).window_law (h.word (k+m)) (le_refl (k+m)) u]

theorem WalkIID.strict_recurrence (h : WalkIID X μ) {H p : ℝ} {N j K : ℕ}
    (hm : 0 < m)
    (hs : p ≤ μ.real {ω | Separated N (j*m) K H (X ω)}) :
    (p - (N:ℝ) * (3/4:ℝ)^j) * K * (wordMean strictLis X μ m / 2) ≤
      wordMean strictLis X μ (N*(j*m)) := by
  let t := wordMean strictLis X μ m / 2
  let u := ⌈t⌉₊
  let M := j*m
  let D (b : Fin N) := {ω | strictLis M (shiftWord (M*b.val) (X ω)) < u}
  let A := {ω | K*u ≤ strictLis (N*M) (X ω)}
  have hD (b : Fin N) : μ.real (D b) ≤ (3/4:ℝ)^j := by
    have he : {ω | strictLis M (X ω) < u} = {ω | (strictLis M (X ω):ℝ) < t} :=
      Set.ext (fun _ ↦ Nat.lt_ceil)
    unfold D
    rw [h.shift_failure,he]
    exact h.strict_lower_blocks hm j
  have hu : μ.real (⋃ b : Fin N, D b) ≤ (N:ℝ) * (3/4:ℝ)^j := by
    refine (measureReal_iUnion_fintype_le D).trans ?_
    have hb := sum_le_sum (s := (univ : Finset (Fin N))) (fun b _ ↦ hD b)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hb
  have hsub : {ω | Separated N M K H (X ω)} ⊆ A ∪ ⋃ b : Fin N, D b := by
    intro ω hw
    by_cases hbad : ω ∈ ⋃ b : Fin N, D b
    · exact Or.inr hbad
    refine Or.inl (Separated.concatenate (T := u) hw (fun b hb ↦ not_lt.mp ?_))
    exact fun hlt ↦ hbad (Set.mem_iUnion.mpr ⟨⟨b,hb⟩,hlt⟩)
  have hprob : p - (N:ℝ)*(3/4:ℝ)^j ≤ μ.real A := by
    have hp := hs.trans ((measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_union_le _ _))
    linarith only [hu,hp]
  have hpos : 0 ≤ t := div_nonneg (zero_le_one.trans
    ((strict_wordScore d).mean_pos (μ := μ) h.measurable (strict_nonempty hm))) (by norm_num)
  calc
    _ ≤ μ.real A * (K:ℝ) * t := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg _)) hpos
    _ ≤ μ.real A * (K:ℝ) * (u:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) (mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))
    _ = ((K*u:ℕ):ℝ) * μ.real A := by push_cast; ring
    _ ≤ _ := ((strict_wordScore d).restart (h.word (N*M))).markov (K*u)

#print axioms WalkIID.strict_recurrence
end
end KiwiLean.P5d
