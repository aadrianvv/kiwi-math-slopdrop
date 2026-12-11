import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_38_5 : List ℕ := List.replicate 33 37
private theorem margin_38_5 : 0 < concreteMedium 38 5 ref_38_5 := by decide +kernel
theorem cert_38_5 : ∃ r : List ℕ, r.length = 33 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 5 r :=
  ⟨ref_38_5, by decide +kernel, by decide +kernel, margin_38_5⟩

private def ref_38_6 : List ℕ := List.replicate 32 37
private theorem margin_38_6 : 0 < concreteMedium 38 6 ref_38_6 := by decide +kernel
theorem cert_38_6 : ∃ r : List ℕ, r.length = 32 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 6 r :=
  ⟨ref_38_6, by decide +kernel, by decide +kernel, margin_38_6⟩

private def ref_38_7 : List ℕ := List.replicate 31 37
private theorem margin_38_7 : 0 < concreteMedium 38 7 ref_38_7 := by decide +kernel
theorem cert_38_7 : ∃ r : List ℕ, r.length = 31 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 7 r :=
  ⟨ref_38_7, by decide +kernel, by decide +kernel, margin_38_7⟩

private def ref_38_8 : List ℕ := List.replicate 30 37
private theorem margin_38_8 : 0 < concreteMedium 38 8 ref_38_8 := by decide +kernel
theorem cert_38_8 : ∃ r : List ℕ, r.length = 30 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 8 r :=
  ⟨ref_38_8, by decide +kernel, by decide +kernel, margin_38_8⟩

private def ref_38_9 : List ℕ := List.replicate 29 37
private theorem margin_38_9 : 0 < concreteMedium 38 9 ref_38_9 := by decide +kernel
theorem cert_38_9 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 9 r :=
  ⟨ref_38_9, by decide +kernel, by decide +kernel, margin_38_9⟩

private def ref_38_10 : List ℕ := List.replicate 28 37
private theorem margin_38_10 : 0 < concreteMedium 38 10 ref_38_10 := by decide +kernel
theorem cert_38_10 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 10 r :=
  ⟨ref_38_10, by decide +kernel, by decide +kernel, margin_38_10⟩

private def ref_38_11 : List ℕ := List.replicate 27 37
private theorem margin_38_11 : 0 < concreteMedium 38 11 ref_38_11 := by decide +kernel
theorem cert_38_11 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 11 r :=
  ⟨ref_38_11, by decide +kernel, by decide +kernel, margin_38_11⟩

private def ref_38_12 : List ℕ := List.replicate 26 37
private theorem margin_38_12 : 0 < concreteMedium 38 12 ref_38_12 := by decide +kernel
theorem cert_38_12 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 12 r :=
  ⟨ref_38_12, by decide +kernel, by decide +kernel, margin_38_12⟩

end KiwiLean.AuditC3
