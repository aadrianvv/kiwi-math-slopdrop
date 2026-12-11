import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_34_11 : List ℕ := List.replicate 23 33
private theorem margin_34_11 : 0 < concreteMedium 34 11 ref_34_11 := by decide +kernel
theorem cert_34_11 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 11 r :=
  ⟨ref_34_11, by decide +kernel, by decide +kernel, margin_34_11⟩

private def ref_34_12 : List ℕ := List.replicate 22 33
private theorem margin_34_12 : 0 < concreteMedium 34 12 ref_34_12 := by decide +kernel
theorem cert_34_12 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 12 r :=
  ⟨ref_34_12, by decide +kernel, by decide +kernel, margin_34_12⟩

private def ref_34_13 : List ℕ := List.replicate 21 33
private theorem margin_34_13 : 0 < concreteMedium 34 13 ref_34_13 := by decide +kernel
theorem cert_34_13 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 13 r :=
  ⟨ref_34_13, by decide +kernel, by decide +kernel, margin_34_13⟩

private def ref_34_14 : List ℕ := List.replicate 20 33
private theorem margin_34_14 : 0 < concreteMedium 34 14 ref_34_14 := by decide +kernel
theorem cert_34_14 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 14 r :=
  ⟨ref_34_14, by decide +kernel, by decide +kernel, margin_34_14⟩

private def ref_34_15 : List ℕ := List.replicate 19 33
private theorem margin_34_15 : 0 < concreteMedium 34 15 ref_34_15 := by decide +kernel
theorem cert_34_15 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 15 r :=
  ⟨ref_34_15, by decide +kernel, by decide +kernel, margin_34_15⟩

private def ref_34_16 : List ℕ := List.replicate 18 33
private theorem margin_34_16 : 0 < concreteMedium 34 16 ref_34_16 := by decide +kernel
theorem cert_34_16 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 16 r :=
  ⟨ref_34_16, by decide +kernel, by decide +kernel, margin_34_16⟩

private def ref_34_17 : List ℕ := List.replicate 17 33
private theorem margin_34_17 : 0 < concreteMedium 34 17 ref_34_17 := by decide +kernel
theorem cert_34_17 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 17 r :=
  ⟨ref_34_17, by decide +kernel, by decide +kernel, margin_34_17⟩

private def ref_34_18 : List ℕ := List.replicate 16 33
private theorem margin_34_18 : 0 < concreteMedium 34 18 ref_34_18 := by decide +kernel
theorem cert_34_18 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 18 r :=
  ⟨ref_34_18, by decide +kernel, by decide +kernel, margin_34_18⟩

end KiwiLean.AuditC3
