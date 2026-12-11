import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_39_15 : List ℕ := List.replicate 24 38
private theorem margin_39_15 : 0 < concreteMedium 39 15 ref_39_15 := by decide +kernel
theorem cert_39_15 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 15 r :=
  ⟨ref_39_15, by decide +kernel, by decide +kernel, margin_39_15⟩

private def ref_39_16 : List ℕ := List.replicate 23 38
private theorem margin_39_16 : 0 < concreteMedium 39 16 ref_39_16 := by decide +kernel
theorem cert_39_16 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 16 r :=
  ⟨ref_39_16, by decide +kernel, by decide +kernel, margin_39_16⟩

private def ref_39_17 : List ℕ := List.replicate 22 38
private theorem margin_39_17 : 0 < concreteMedium 39 17 ref_39_17 := by decide +kernel
theorem cert_39_17 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 17 r :=
  ⟨ref_39_17, by decide +kernel, by decide +kernel, margin_39_17⟩

private def ref_39_18 : List ℕ := List.replicate 21 38
private theorem margin_39_18 : 0 < concreteMedium 39 18 ref_39_18 := by decide +kernel
theorem cert_39_18 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 18 r :=
  ⟨ref_39_18, by decide +kernel, by decide +kernel, margin_39_18⟩

private def ref_39_19 : List ℕ := List.replicate 20 38
private theorem margin_39_19 : 0 < concreteMedium 39 19 ref_39_19 := by decide +kernel
theorem cert_39_19 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 19 r :=
  ⟨ref_39_19, by decide +kernel, by decide +kernel, margin_39_19⟩

private def ref_39_20 : List ℕ := List.replicate 19 38
private theorem margin_39_20 : 0 < concreteMedium 39 20 ref_39_20 := by decide +kernel
theorem cert_39_20 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 20 r :=
  ⟨ref_39_20, by decide +kernel, by decide +kernel, margin_39_20⟩

private def ref_39_21 : List ℕ := List.replicate 18 38
private theorem margin_39_21 : 0 < concreteMedium 39 21 ref_39_21 := by decide +kernel
theorem cert_39_21 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 21 r :=
  ⟨ref_39_21, by decide +kernel, by decide +kernel, margin_39_21⟩

private def ref_39_22 : List ℕ := List.replicate 17 38
private theorem margin_39_22 : 0 < concreteMedium 39 22 ref_39_22 := by decide +kernel
theorem cert_39_22 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 22 r :=
  ⟨ref_39_22, by decide +kernel, by decide +kernel, margin_39_22⟩

end KiwiLean.AuditC3
