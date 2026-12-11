import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_12_2 : List ℕ := List.replicate 1 4 ++ List.replicate 9 5
private theorem margin_12_2 : 0 < concreteMedium 12 2 ref_12_2 := by decide +kernel
theorem cert_12_2 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 2 r :=
  ⟨ref_12_2, by decide +kernel, by decide +kernel, margin_12_2⟩

private def ref_12_3 : List ℕ := List.replicate 4 9 ++ List.replicate 5 11
private theorem margin_12_3 : 0 < concreteMedium 12 3 ref_12_3 := by decide +kernel
theorem cert_12_3 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 3 r :=
  ⟨ref_12_3, by decide +kernel, by decide +kernel, margin_12_3⟩

private def ref_12_4 : List ℕ := List.replicate 8 11
private theorem margin_12_4 : 0 < concreteMedium 12 4 ref_12_4 := by decide +kernel
theorem cert_12_4 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 4 r :=
  ⟨ref_12_4, by decide +kernel, by decide +kernel, margin_12_4⟩

private def ref_12_5 : List ℕ := List.replicate 7 11
private theorem margin_12_5 : 0 < concreteMedium 12 5 ref_12_5 := by decide +kernel
theorem cert_12_5 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 5 r :=
  ⟨ref_12_5, by decide +kernel, by decide +kernel, margin_12_5⟩

private def ref_12_6 : List ℕ := List.replicate 6 11
private theorem margin_12_6 : 0 < concreteMedium 12 6 ref_12_6 := by decide +kernel
theorem cert_12_6 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 6 r :=
  ⟨ref_12_6, by decide +kernel, by decide +kernel, margin_12_6⟩

private def ref_12_7 : List ℕ := List.replicate 5 11
private theorem margin_12_7 : 0 < concreteMedium 12 7 ref_12_7 := by decide +kernel
theorem cert_12_7 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 7 r :=
  ⟨ref_12_7, by decide +kernel, by decide +kernel, margin_12_7⟩

private def ref_12_8 : List ℕ := List.replicate 4 11
private theorem margin_12_8 : 0 < concreteMedium 12 8 ref_12_8 := by decide +kernel
theorem cert_12_8 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 8 r :=
  ⟨ref_12_8, by decide +kernel, by decide +kernel, margin_12_8⟩

private def ref_12_9 : List ℕ := List.replicate 3 11
private theorem margin_12_9 : 0 < concreteMedium 12 9 ref_12_9 := by decide +kernel
theorem cert_12_9 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 9 r :=
  ⟨ref_12_9, by decide +kernel, by decide +kernel, margin_12_9⟩

end KiwiLean.AuditC3
