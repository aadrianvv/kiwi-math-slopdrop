import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_29_22 : List ℕ := List.replicate 7 28
private theorem margin_29_22 : 0 < concreteMedium 29 22 ref_29_22 := by decide +kernel
theorem cert_29_22 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 22 r :=
  ⟨ref_29_22, by decide +kernel, by decide +kernel, margin_29_22⟩

private def ref_29_23 : List ℕ := List.replicate 6 28
private theorem margin_29_23 : 0 < concreteMedium 29 23 ref_29_23 := by decide +kernel
theorem cert_29_23 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 23 r :=
  ⟨ref_29_23, by decide +kernel, by decide +kernel, margin_29_23⟩

private def ref_29_24 : List ℕ := List.replicate 5 28
private theorem margin_29_24 : 0 < concreteMedium 29 24 ref_29_24 := by decide +kernel
theorem cert_29_24 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 24 r :=
  ⟨ref_29_24, by decide +kernel, by decide +kernel, margin_29_24⟩

private def ref_29_25 : List ℕ := List.replicate 4 28
private theorem margin_29_25 : 0 < concreteMedium 29 25 ref_29_25 := by decide +kernel
theorem cert_29_25 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 25 r :=
  ⟨ref_29_25, by decide +kernel, by decide +kernel, margin_29_25⟩

private def ref_29_26 : List ℕ := List.replicate 3 28
private theorem margin_29_26 : 0 < concreteMedium 29 26 ref_29_26 := by decide +kernel
theorem cert_29_26 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 26 r :=
  ⟨ref_29_26, by decide +kernel, by decide +kernel, margin_29_26⟩

private def ref_29_27 : List ℕ := List.replicate 2 28
private theorem margin_29_27 : 0 < concreteMedium 29 27 ref_29_27 := by decide +kernel
theorem cert_29_27 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 27 r :=
  ⟨ref_29_27, by decide +kernel, by decide +kernel, margin_29_27⟩

private def ref_29_28 : List ℕ := List.replicate 1 28
private theorem margin_29_28 : 0 < concreteMedium 29 28 ref_29_28 := by decide +kernel
theorem cert_29_28 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 28 r :=
  ⟨ref_29_28, by decide +kernel, by decide +kernel, margin_29_28⟩

private def ref_30_0 : List ℕ := List.replicate 27 4 ++ List.replicate 3 29
private theorem margin_30_0 : 0 < concreteMedium 30 0 ref_30_0 := by decide +kernel
theorem cert_30_0 : ∃ r : List ℕ, r.length = 30 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 0 r :=
  ⟨ref_30_0, by decide +kernel, by decide +kernel, margin_30_0⟩

end KiwiLean.AuditC3
