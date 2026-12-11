import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_17_4 : List ℕ := List.replicate 13 16
private theorem margin_17_4 : 0 < concreteMedium 17 4 ref_17_4 := by decide +kernel
theorem cert_17_4 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 4 r :=
  ⟨ref_17_4, by decide +kernel, by decide +kernel, margin_17_4⟩

private def ref_17_5 : List ℕ := List.replicate 12 16
private theorem margin_17_5 : 0 < concreteMedium 17 5 ref_17_5 := by decide +kernel
theorem cert_17_5 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 5 r :=
  ⟨ref_17_5, by decide +kernel, by decide +kernel, margin_17_5⟩

private def ref_17_6 : List ℕ := List.replicate 11 16
private theorem margin_17_6 : 0 < concreteMedium 17 6 ref_17_6 := by decide +kernel
theorem cert_17_6 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 6 r :=
  ⟨ref_17_6, by decide +kernel, by decide +kernel, margin_17_6⟩

private def ref_17_7 : List ℕ := List.replicate 10 16
private theorem margin_17_7 : 0 < concreteMedium 17 7 ref_17_7 := by decide +kernel
theorem cert_17_7 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 7 r :=
  ⟨ref_17_7, by decide +kernel, by decide +kernel, margin_17_7⟩

private def ref_17_8 : List ℕ := List.replicate 9 16
private theorem margin_17_8 : 0 < concreteMedium 17 8 ref_17_8 := by decide +kernel
theorem cert_17_8 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 8 r :=
  ⟨ref_17_8, by decide +kernel, by decide +kernel, margin_17_8⟩

private def ref_17_9 : List ℕ := List.replicate 8 16
private theorem margin_17_9 : 0 < concreteMedium 17 9 ref_17_9 := by decide +kernel
theorem cert_17_9 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 9 r :=
  ⟨ref_17_9, by decide +kernel, by decide +kernel, margin_17_9⟩

private def ref_17_10 : List ℕ := List.replicate 7 16
private theorem margin_17_10 : 0 < concreteMedium 17 10 ref_17_10 := by decide +kernel
theorem cert_17_10 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 10 r :=
  ⟨ref_17_10, by decide +kernel, by decide +kernel, margin_17_10⟩

private def ref_17_11 : List ℕ := List.replicate 6 16
private theorem margin_17_11 : 0 < concreteMedium 17 11 ref_17_11 := by decide +kernel
theorem cert_17_11 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 11 r :=
  ⟨ref_17_11, by decide +kernel, by decide +kernel, margin_17_11⟩

end KiwiLean.AuditC3
