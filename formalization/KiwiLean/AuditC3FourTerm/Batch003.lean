import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_11_5 : List ℕ := List.replicate 6 39
private theorem margin_11_5 : 0 < concreteMedium 11 5 ref_11_5 := by decide +kernel
theorem cert_11_5 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 5 r :=
  ⟨ref_11_5, by decide +kernel, by decide +kernel, margin_11_5⟩

private def ref_11_6 : List ℕ := List.replicate 5 39
private theorem margin_11_6 : 0 < concreteMedium 11 6 ref_11_6 := by decide +kernel
theorem cert_11_6 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 6 r :=
  ⟨ref_11_6, by decide +kernel, by decide +kernel, margin_11_6⟩

private def ref_11_7 : List ℕ := List.replicate 4 39
private theorem margin_11_7 : 0 < concreteMedium 11 7 ref_11_7 := by decide +kernel
theorem cert_11_7 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 7 r :=
  ⟨ref_11_7, by decide +kernel, by decide +kernel, margin_11_7⟩

private def ref_11_8 : List ℕ := List.replicate 3 39
private theorem margin_11_8 : 0 < concreteMedium 11 8 ref_11_8 := by decide +kernel
theorem cert_11_8 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 8 r :=
  ⟨ref_11_8, by decide +kernel, by decide +kernel, margin_11_8⟩

private def ref_11_9 : List ℕ := List.replicate 2 39
private theorem margin_11_9 : 0 < concreteMedium 11 9 ref_11_9 := by decide +kernel
theorem cert_11_9 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 9 r :=
  ⟨ref_11_9, by decide +kernel, by decide +kernel, margin_11_9⟩

private def ref_11_10 : List ℕ := List.replicate 1 39
private theorem margin_11_10 : 0 < concreteMedium 11 10 ref_11_10 := by decide +kernel
theorem cert_11_10 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 10 r :=
  ⟨ref_11_10, by decide +kernel, by decide +kernel, margin_11_10⟩

private def ref_12_0 : List ℕ := List.replicate 12 4
private theorem margin_12_0 : 0 < concreteMedium 12 0 ref_12_0 := by decide +kernel
theorem cert_12_0 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 0 r :=
  ⟨ref_12_0, by decide +kernel, by decide +kernel, margin_12_0⟩

private def ref_12_1 : List ℕ := List.replicate 11 4
private theorem margin_12_1 : 0 < concreteMedium 12 1 ref_12_1 := by decide +kernel
theorem cert_12_1 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 1 r :=
  ⟨ref_12_1, by decide +kernel, by decide +kernel, margin_12_1⟩

end KiwiLean.AuditC3
