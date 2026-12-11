import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_19_9 : List ℕ := List.replicate 10 18
private theorem margin_19_9 : 0 < concreteMedium 19 9 ref_19_9 := by decide +kernel
theorem cert_19_9 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 9 r :=
  ⟨ref_19_9, by decide +kernel, by decide +kernel, margin_19_9⟩

private def ref_19_10 : List ℕ := List.replicate 9 18
private theorem margin_19_10 : 0 < concreteMedium 19 10 ref_19_10 := by decide +kernel
theorem cert_19_10 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 10 r :=
  ⟨ref_19_10, by decide +kernel, by decide +kernel, margin_19_10⟩

private def ref_19_11 : List ℕ := List.replicate 8 18
private theorem margin_19_11 : 0 < concreteMedium 19 11 ref_19_11 := by decide +kernel
theorem cert_19_11 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 11 r :=
  ⟨ref_19_11, by decide +kernel, by decide +kernel, margin_19_11⟩

private def ref_19_12 : List ℕ := List.replicate 7 18
private theorem margin_19_12 : 0 < concreteMedium 19 12 ref_19_12 := by decide +kernel
theorem cert_19_12 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 12 r :=
  ⟨ref_19_12, by decide +kernel, by decide +kernel, margin_19_12⟩

private def ref_19_13 : List ℕ := List.replicate 6 18
private theorem margin_19_13 : 0 < concreteMedium 19 13 ref_19_13 := by decide +kernel
theorem cert_19_13 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 13 r :=
  ⟨ref_19_13, by decide +kernel, by decide +kernel, margin_19_13⟩

private def ref_19_14 : List ℕ := List.replicate 5 18
private theorem margin_19_14 : 0 < concreteMedium 19 14 ref_19_14 := by decide +kernel
theorem cert_19_14 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 14 r :=
  ⟨ref_19_14, by decide +kernel, by decide +kernel, margin_19_14⟩

private def ref_19_15 : List ℕ := List.replicate 4 18
private theorem margin_19_15 : 0 < concreteMedium 19 15 ref_19_15 := by decide +kernel
theorem cert_19_15 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 15 r :=
  ⟨ref_19_15, by decide +kernel, by decide +kernel, margin_19_15⟩

private def ref_19_16 : List ℕ := List.replicate 3 18
private theorem margin_19_16 : 0 < concreteMedium 19 16 ref_19_16 := by decide +kernel
theorem cert_19_16 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 16 r :=
  ⟨ref_19_16, by decide +kernel, by decide +kernel, margin_19_16⟩

end KiwiLean.AuditC3
