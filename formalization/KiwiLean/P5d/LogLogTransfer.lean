import KiwiLean.P5d.LogLogError

/-! A transfer theorem with no coupling assumption. Only the two
dyadic expected logarithms (logarithms of expected lengths) enter. -/
namespace KiwiLean.P5d
open MeasureTheory Filter
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {d : ℕ} {X : Ω → ℕ → VectorD d} {γ : ℝ}

theorem WalkIID.loglog_transfer_bound (h : WalkIID X (P : Measure Ω)) (hγ : 0 ≤ γ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : DyadicLogBound (expectedStrict P X) γ A)
    (hw : DyadicLogBound (expectedWeak P X) γ B) :
    LogLogBound (expectedStrict P X) γ (2*A + γ * Real.log 2) ∧
    LogLogBound (expectedWeak P X) γ (2*B + γ * Real.log 2) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      LogLogBound (fun n ↦ (strictLis n (X ω):ℝ)) γ (2*(A+2) + γ * Real.log 2) ∧
      LogLogBound (fun n ↦ (weakLis n (X ω):ℝ)) γ (2*(B+2) + γ * Real.log 2) := by
  have hp (n : ℕ) (hn : 0 < n) : 1 ≤ expectedWeak P X n :=
    one_le_countMean (fun ω ↦ weak_pos hn (X ω)) (h.weak_integrable n)
  refine ⟨hs.all_horizons hA hγ h.strict_mean_pos h.strict_mean_mono,
    hw.all_horizons hB hγ hp ((weak_wordScore d).mean_mono h.measurable),?_⟩
  filter_upwards [h.ae_strict,h.ae_weak] with ω hs' hw'
  have hu (n : ℕ) (hn : 0 < n) : (1:ℝ) ≤ strictLis n (X ω) := by
    exact_mod_cast (show 1 ≤ strictLis n (X ω) from strict_nonempty hn _)
  have hv (n : ℕ) (hn : 0 < n) : (1:ℝ) ≤ weakLis n (X ω) := by
    exact_mod_cast (show 1 ≤ weakLis n (X ω) from weak_pos hn _)
  exact ⟨(hs.comparison h.strict_mean_pos hu hs').all_horizons (by positivity) hγ hu
      (fun _ _ hij ↦ Nat.cast_le.mpr ((strict_wordScore d).mono hij (X ω))),
    (hw.comparison hp hv hw').all_horizons (by positivity) hγ hv
      (fun _ _ hij ↦ Nat.cast_le.mpr ((weak_wordScore d).mono hij (X ω)))⟩

theorem WalkIID.loglog_transfer (h : WalkIID X (P : Measure Ω)) (hγ : 0 ≤ γ)
    (hs : DyadicLogError (expectedStrict P X) γ)
    (hw : DyadicLogError (expectedWeak P X) γ) :
    LogLogError (expectedStrict P X) γ ∧
    LogLogError (expectedWeak P X) γ ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      LogLogError (fun n ↦ (strictLis n (X ω):ℝ)) γ ∧
      LogLogError (fun n ↦ (weakLis n (X ω):ℝ)) γ := by
  obtain ⟨A,hA,h₁⟩ := hs
  obtain ⟨B,hB,h₂⟩ := hw
  obtain ⟨ha,hb,hc⟩ := h.loglog_transfer_bound hγ hA hB h₁ h₂
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⟨2*A + γ * Real.log 2,by positivity,ha⟩,
    ⟨2*B + γ * Real.log 2,by positivity,hb⟩,?_⟩
  filter_upwards [hc] with ω hω
  exact ⟨⟨2*(A+2) + γ * Real.log 2,by positivity,hω.1⟩,
    ⟨2*(B+2) + γ * Real.log 2,by positivity,hω.2⟩⟩

#print axioms WalkIID.loglog_transfer_bound
#print axioms WalkIID.loglog_transfer
end
end KiwiLean.P5d
