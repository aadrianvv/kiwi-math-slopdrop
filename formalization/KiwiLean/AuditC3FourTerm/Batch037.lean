import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_26_7 : List ℕ := List.replicate 19 25
private theorem margin_26_7 : 0 < concreteMedium 26 7 ref_26_7 := by decide +kernel
theorem cert_26_7 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 7 r :=
  ⟨ref_26_7, by decide +kernel, by decide +kernel, margin_26_7⟩

private def ref_26_8 : List ℕ := List.replicate 18 25
private theorem margin_26_8 : 0 < concreteMedium 26 8 ref_26_8 := by decide +kernel
theorem cert_26_8 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 8 r :=
  ⟨ref_26_8, by decide +kernel, by decide +kernel, margin_26_8⟩

private def ref_26_9 : List ℕ := List.replicate 17 25
private theorem margin_26_9 : 0 < concreteMedium 26 9 ref_26_9 := by decide +kernel
theorem cert_26_9 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 9 r :=
  ⟨ref_26_9, by decide +kernel, by decide +kernel, margin_26_9⟩

private def ref_26_10 : List ℕ := List.replicate 16 25
private theorem margin_26_10 : 0 < concreteMedium 26 10 ref_26_10 := by decide +kernel
theorem cert_26_10 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 10 r :=
  ⟨ref_26_10, by decide +kernel, by decide +kernel, margin_26_10⟩

private def ref_26_11 : List ℕ := List.replicate 15 25
private theorem margin_26_11 : 0 < concreteMedium 26 11 ref_26_11 := by decide +kernel
theorem cert_26_11 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 11 r :=
  ⟨ref_26_11, by decide +kernel, by decide +kernel, margin_26_11⟩

private def ref_26_12 : List ℕ := List.replicate 14 25
private theorem margin_26_12 : 0 < concreteMedium 26 12 ref_26_12 := by decide +kernel
theorem cert_26_12 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 12 r :=
  ⟨ref_26_12, by decide +kernel, by decide +kernel, margin_26_12⟩

private def ref_26_13 : List ℕ := List.replicate 13 25
private theorem margin_26_13 : 0 < concreteMedium 26 13 ref_26_13 := by decide +kernel
theorem cert_26_13 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 13 r :=
  ⟨ref_26_13, by decide +kernel, by decide +kernel, margin_26_13⟩

private def ref_26_14 : List ℕ := List.replicate 12 25
private theorem margin_26_14 : 0 < concreteMedium 26 14 ref_26_14 := by decide +kernel
theorem cert_26_14 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 14 r :=
  ⟨ref_26_14, by decide +kernel, by decide +kernel, margin_26_14⟩

end KiwiLean.AuditC3
