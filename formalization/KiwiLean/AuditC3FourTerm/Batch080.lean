import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_37_10 : List ℕ := List.replicate 27 36
private theorem margin_37_10 : 0 < concreteMedium 37 10 ref_37_10 := by decide +kernel
theorem cert_37_10 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 10 r :=
  ⟨ref_37_10, by decide +kernel, by decide +kernel, margin_37_10⟩

private def ref_37_11 : List ℕ := List.replicate 26 36
private theorem margin_37_11 : 0 < concreteMedium 37 11 ref_37_11 := by decide +kernel
theorem cert_37_11 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 11 r :=
  ⟨ref_37_11, by decide +kernel, by decide +kernel, margin_37_11⟩

private def ref_37_12 : List ℕ := List.replicate 25 36
private theorem margin_37_12 : 0 < concreteMedium 37 12 ref_37_12 := by decide +kernel
theorem cert_37_12 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 12 r :=
  ⟨ref_37_12, by decide +kernel, by decide +kernel, margin_37_12⟩

private def ref_37_13 : List ℕ := List.replicate 24 36
private theorem margin_37_13 : 0 < concreteMedium 37 13 ref_37_13 := by decide +kernel
theorem cert_37_13 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 13 r :=
  ⟨ref_37_13, by decide +kernel, by decide +kernel, margin_37_13⟩

private def ref_37_14 : List ℕ := List.replicate 23 36
private theorem margin_37_14 : 0 < concreteMedium 37 14 ref_37_14 := by decide +kernel
theorem cert_37_14 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 14 r :=
  ⟨ref_37_14, by decide +kernel, by decide +kernel, margin_37_14⟩

private def ref_37_15 : List ℕ := List.replicate 22 36
private theorem margin_37_15 : 0 < concreteMedium 37 15 ref_37_15 := by decide +kernel
theorem cert_37_15 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 15 r :=
  ⟨ref_37_15, by decide +kernel, by decide +kernel, margin_37_15⟩

private def ref_37_16 : List ℕ := List.replicate 21 36
private theorem margin_37_16 : 0 < concreteMedium 37 16 ref_37_16 := by decide +kernel
theorem cert_37_16 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 16 r :=
  ⟨ref_37_16, by decide +kernel, by decide +kernel, margin_37_16⟩

private def ref_37_17 : List ℕ := List.replicate 20 36
private theorem margin_37_17 : 0 < concreteMedium 37 17 ref_37_17 := by decide +kernel
theorem cert_37_17 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 17 r :=
  ⟨ref_37_17, by decide +kernel, by decide +kernel, margin_37_17⟩

end KiwiLean.AuditC3
