import KiwiLean.P5a.LaunchMass

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

variable {d b : ℝ} {w : ℕ → Bool} {J : Set ℝ}

/-- After a first signed hit, disregard the requested sign, use the
same killed transition on the remaining event slots, then put the
sign back. This costs a factor of two, not the reciprocal probability
of the full skeleton word. -/
theorem trial_pair (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hu : w k = true)
    (hJ : MeasurableSet J) (hpos : ∀ x ∈ J, 0 ≤ x)
    (hE : Early j E) (hh : ∀ ω ∈ E, ω ∈ matched R N w j)
    (m n : ℕ) (hb : 0 ≤ b) (hl : ∀ z, land π R n (J.indicator 1) z ≤ b) :
    (source π).real (trial E R d N k j w J m ∩ trial E R d N k j w J (m+n)) ≤
      2*b * (source π).real (trial E R d N k j w J m) := by
  let F := released E R d N k j
  let i := j+1+m
  let B := F ∩ hit R N k J i
  have he := early_released R d N k hE
  have hi : j+1 ≤ i := Nat.le_add_right _ _
  have hdata (ω : Tape) (hω : ω ∈ F) := released_data hh hω
  have hB : Early i B := early_inter (early_later he hi) (early_hit R N k hJ i)
  have hc (ω : Tape) (hω : ω ∈ B) :
      ω ∈ matched R N w i ∧ (path R N i ω).2.2 ≤ k :=
    ⟨flight_preserves hi (hdata _ hω.1).2.1.1.le hω.2.1 (hdata _ hω.1).1,hω.2.1.1.le⟩
  have hfirst := (hit_signed hp hr hu hJ hpos he
    (fun ω hω => ⟨(hdata ω hω).1,(hdata ω hω).2.1.1.le⟩) hi).1
  have hsecond := (hit_signed hp hr hu hJ hpos hB hc (Nat.le_add_right i n)).2
  have ht := (hit_mass hp hr hJ hB (fun _ hw => hw.2.1) n
    (fun ω _ => ⟨((land_test hp (test_bin hJ) R n).2 (offset R (path R N i ω))).1,
      hl _⟩)).2
  have heq : trial E R d N k j w J m ∩ trial E R d N k j w J (m+n) =
      (B ∩ hit R N k J (i+n)) ∩ spells R N w := by
    unfold B F i trial
    rw [← Nat.add_assoc (j+1) m n]
    exact Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1,h.2.1.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,⟨⟨h.1.1.1,h.1.2⟩,h.2⟩⟩⟩
  rw [heq]
  calc
    _ ≤ (1/2:ℝ)^k * (b * (source π).real B) :=
      hsecond.trans (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = 2*b * ((1/2:ℝ)^(k+1) * (source π).real B) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfirst (by positivity)

end
end KiwiLean.P5a.Crossing.Dual.Launch