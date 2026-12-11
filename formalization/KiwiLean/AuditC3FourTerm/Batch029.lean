import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_23_15 : List ℕ := List.replicate 8 22
private theorem margin_23_15 : 0 < concreteMedium 23 15 ref_23_15 := by decide +kernel
theorem cert_23_15 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 15 r :=
  ⟨ref_23_15, by decide +kernel, by decide +kernel, margin_23_15⟩

private def ref_23_16 : List ℕ := List.replicate 7 22
private theorem margin_23_16 : 0 < concreteMedium 23 16 ref_23_16 := by decide +kernel
theorem cert_23_16 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 16 r :=
  ⟨ref_23_16, by decide +kernel, by decide +kernel, margin_23_16⟩

private def ref_23_17 : List ℕ := List.replicate 6 22
private theorem margin_23_17 : 0 < concreteMedium 23 17 ref_23_17 := by decide +kernel
theorem cert_23_17 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 17 r :=
  ⟨ref_23_17, by decide +kernel, by decide +kernel, margin_23_17⟩

private def ref_23_18 : List ℕ := List.replicate 5 22
private theorem margin_23_18 : 0 < concreteMedium 23 18 ref_23_18 := by decide +kernel
theorem cert_23_18 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 18 r :=
  ⟨ref_23_18, by decide +kernel, by decide +kernel, margin_23_18⟩

private def ref_23_19 : List ℕ := List.replicate 4 22
private theorem margin_23_19 : 0 < concreteMedium 23 19 ref_23_19 := by decide +kernel
theorem cert_23_19 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 19 r :=
  ⟨ref_23_19, by decide +kernel, by decide +kernel, margin_23_19⟩

private def ref_23_20 : List ℕ := List.replicate 3 22
private theorem margin_23_20 : 0 < concreteMedium 23 20 ref_23_20 := by decide +kernel
theorem cert_23_20 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 20 r :=
  ⟨ref_23_20, by decide +kernel, by decide +kernel, margin_23_20⟩

private def ref_23_21 : List ℕ := List.replicate 2 22
private theorem margin_23_21 : 0 < concreteMedium 23 21 ref_23_21 := by decide +kernel
theorem cert_23_21 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 21 r :=
  ⟨ref_23_21, by decide +kernel, by decide +kernel, margin_23_21⟩

private def ref_23_22 : List ℕ := List.replicate 1 22
private theorem margin_23_22 : 0 < concreteMedium 23 22 ref_23_22 := by decide +kernel
theorem cert_23_22 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 22 r :=
  ⟨ref_23_22, by decide +kernel, by decide +kernel, margin_23_22⟩

end KiwiLean.AuditC3
