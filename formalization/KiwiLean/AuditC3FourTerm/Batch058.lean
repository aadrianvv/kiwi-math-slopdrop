import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_32_4 : List ℕ := List.replicate 28 31
private theorem margin_32_4 : 0 < concreteMedium 32 4 ref_32_4 := by decide +kernel
theorem cert_32_4 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 4 r :=
  ⟨ref_32_4, by decide +kernel, by decide +kernel, margin_32_4⟩

private def ref_32_5 : List ℕ := List.replicate 27 31
private theorem margin_32_5 : 0 < concreteMedium 32 5 ref_32_5 := by decide +kernel
theorem cert_32_5 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 5 r :=
  ⟨ref_32_5, by decide +kernel, by decide +kernel, margin_32_5⟩

private def ref_32_6 : List ℕ := List.replicate 26 31
private theorem margin_32_6 : 0 < concreteMedium 32 6 ref_32_6 := by decide +kernel
theorem cert_32_6 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 6 r :=
  ⟨ref_32_6, by decide +kernel, by decide +kernel, margin_32_6⟩

private def ref_32_7 : List ℕ := List.replicate 25 31
private theorem margin_32_7 : 0 < concreteMedium 32 7 ref_32_7 := by decide +kernel
theorem cert_32_7 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 7 r :=
  ⟨ref_32_7, by decide +kernel, by decide +kernel, margin_32_7⟩

private def ref_32_8 : List ℕ := List.replicate 24 31
private theorem margin_32_8 : 0 < concreteMedium 32 8 ref_32_8 := by decide +kernel
theorem cert_32_8 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 8 r :=
  ⟨ref_32_8, by decide +kernel, by decide +kernel, margin_32_8⟩

private def ref_32_9 : List ℕ := List.replicate 23 31
private theorem margin_32_9 : 0 < concreteMedium 32 9 ref_32_9 := by decide +kernel
theorem cert_32_9 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 9 r :=
  ⟨ref_32_9, by decide +kernel, by decide +kernel, margin_32_9⟩

private def ref_32_10 : List ℕ := List.replicate 22 31
private theorem margin_32_10 : 0 < concreteMedium 32 10 ref_32_10 := by decide +kernel
theorem cert_32_10 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 10 r :=
  ⟨ref_32_10, by decide +kernel, by decide +kernel, margin_32_10⟩

private def ref_32_11 : List ℕ := List.replicate 21 31
private theorem margin_32_11 : 0 < concreteMedium 32 11 ref_32_11 := by decide +kernel
theorem cert_32_11 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 11 r :=
  ⟨ref_32_11, by decide +kernel, by decide +kernel, margin_32_11⟩

end KiwiLean.AuditC3
