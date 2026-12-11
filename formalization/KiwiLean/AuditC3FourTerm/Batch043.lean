import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_28_2 : List ℕ := List.replicate 12 5 ++ List.replicate 1 9 ++ List.replicate 13 27
private theorem margin_28_2 : 0 < concreteMedium 28 2 ref_28_2 := by decide +kernel
theorem cert_28_2 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 2 r :=
  ⟨ref_28_2, by decide +kernel, by decide +kernel, margin_28_2⟩

private def ref_28_3 : List ℕ := List.replicate 10 9 ++ List.replicate 15 27
private theorem margin_28_3 : 0 < concreteMedium 28 3 ref_28_3 := by decide +kernel
theorem cert_28_3 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 3 r :=
  ⟨ref_28_3, by decide +kernel, by decide +kernel, margin_28_3⟩

private def ref_28_4 : List ℕ := List.replicate 24 27
private theorem margin_28_4 : 0 < concreteMedium 28 4 ref_28_4 := by decide +kernel
theorem cert_28_4 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 4 r :=
  ⟨ref_28_4, by decide +kernel, by decide +kernel, margin_28_4⟩

private def ref_28_5 : List ℕ := List.replicate 23 27
private theorem margin_28_5 : 0 < concreteMedium 28 5 ref_28_5 := by decide +kernel
theorem cert_28_5 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 5 r :=
  ⟨ref_28_5, by decide +kernel, by decide +kernel, margin_28_5⟩

private def ref_28_6 : List ℕ := List.replicate 22 27
private theorem margin_28_6 : 0 < concreteMedium 28 6 ref_28_6 := by decide +kernel
theorem cert_28_6 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 6 r :=
  ⟨ref_28_6, by decide +kernel, by decide +kernel, margin_28_6⟩

private def ref_28_7 : List ℕ := List.replicate 21 27
private theorem margin_28_7 : 0 < concreteMedium 28 7 ref_28_7 := by decide +kernel
theorem cert_28_7 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 7 r :=
  ⟨ref_28_7, by decide +kernel, by decide +kernel, margin_28_7⟩

private def ref_28_8 : List ℕ := List.replicate 20 27
private theorem margin_28_8 : 0 < concreteMedium 28 8 ref_28_8 := by decide +kernel
theorem cert_28_8 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 8 r :=
  ⟨ref_28_8, by decide +kernel, by decide +kernel, margin_28_8⟩

private def ref_28_9 : List ℕ := List.replicate 19 27
private theorem margin_28_9 : 0 < concreteMedium 28 9 ref_28_9 := by decide +kernel
theorem cert_28_9 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 9 r :=
  ⟨ref_28_9, by decide +kernel, by decide +kernel, margin_28_9⟩

end KiwiLean.AuditC3
