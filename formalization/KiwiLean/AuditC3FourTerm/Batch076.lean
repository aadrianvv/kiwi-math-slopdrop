import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_36_14 : List ℕ := List.replicate 22 35
private theorem margin_36_14 : 0 < concreteMedium 36 14 ref_36_14 := by decide +kernel
theorem cert_36_14 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 14 r :=
  ⟨ref_36_14, by decide +kernel, by decide +kernel, margin_36_14⟩

private def ref_36_15 : List ℕ := List.replicate 21 35
private theorem margin_36_15 : 0 < concreteMedium 36 15 ref_36_15 := by decide +kernel
theorem cert_36_15 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 15 r :=
  ⟨ref_36_15, by decide +kernel, by decide +kernel, margin_36_15⟩

private def ref_36_16 : List ℕ := List.replicate 20 35
private theorem margin_36_16 : 0 < concreteMedium 36 16 ref_36_16 := by decide +kernel
theorem cert_36_16 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 16 r :=
  ⟨ref_36_16, by decide +kernel, by decide +kernel, margin_36_16⟩

private def ref_36_17 : List ℕ := List.replicate 19 35
private theorem margin_36_17 : 0 < concreteMedium 36 17 ref_36_17 := by decide +kernel
theorem cert_36_17 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 17 r :=
  ⟨ref_36_17, by decide +kernel, by decide +kernel, margin_36_17⟩

private def ref_36_18 : List ℕ := List.replicate 18 35
private theorem margin_36_18 : 0 < concreteMedium 36 18 ref_36_18 := by decide +kernel
theorem cert_36_18 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 18 r :=
  ⟨ref_36_18, by decide +kernel, by decide +kernel, margin_36_18⟩

private def ref_36_19 : List ℕ := List.replicate 17 35
private theorem margin_36_19 : 0 < concreteMedium 36 19 ref_36_19 := by decide +kernel
theorem cert_36_19 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 19 r :=
  ⟨ref_36_19, by decide +kernel, by decide +kernel, margin_36_19⟩

private def ref_36_20 : List ℕ := List.replicate 16 35
private theorem margin_36_20 : 0 < concreteMedium 36 20 ref_36_20 := by decide +kernel
theorem cert_36_20 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 20 r :=
  ⟨ref_36_20, by decide +kernel, by decide +kernel, margin_36_20⟩

private def ref_36_21 : List ℕ := List.replicate 15 35
private theorem margin_36_21 : 0 < concreteMedium 36 21 ref_36_21 := by decide +kernel
theorem cert_36_21 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 21 r :=
  ⟨ref_36_21, by decide +kernel, by decide +kernel, margin_36_21⟩

end KiwiLean.AuditC3
