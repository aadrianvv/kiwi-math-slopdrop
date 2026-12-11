import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_38_13 : List ℕ := List.replicate 25 37
private theorem margin_38_13 : 0 < concreteMedium 38 13 ref_38_13 := by decide +kernel
theorem cert_38_13 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 13 r :=
  ⟨ref_38_13, by decide +kernel, by decide +kernel, margin_38_13⟩

private def ref_38_14 : List ℕ := List.replicate 24 37
private theorem margin_38_14 : 0 < concreteMedium 38 14 ref_38_14 := by decide +kernel
theorem cert_38_14 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 14 r :=
  ⟨ref_38_14, by decide +kernel, by decide +kernel, margin_38_14⟩

private def ref_38_15 : List ℕ := List.replicate 23 37
private theorem margin_38_15 : 0 < concreteMedium 38 15 ref_38_15 := by decide +kernel
theorem cert_38_15 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 15 r :=
  ⟨ref_38_15, by decide +kernel, by decide +kernel, margin_38_15⟩

private def ref_38_16 : List ℕ := List.replicate 22 37
private theorem margin_38_16 : 0 < concreteMedium 38 16 ref_38_16 := by decide +kernel
theorem cert_38_16 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 16 r :=
  ⟨ref_38_16, by decide +kernel, by decide +kernel, margin_38_16⟩

private def ref_38_17 : List ℕ := List.replicate 21 37
private theorem margin_38_17 : 0 < concreteMedium 38 17 ref_38_17 := by decide +kernel
theorem cert_38_17 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 17 r :=
  ⟨ref_38_17, by decide +kernel, by decide +kernel, margin_38_17⟩

private def ref_38_18 : List ℕ := List.replicate 20 37
private theorem margin_38_18 : 0 < concreteMedium 38 18 ref_38_18 := by decide +kernel
theorem cert_38_18 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 18 r :=
  ⟨ref_38_18, by decide +kernel, by decide +kernel, margin_38_18⟩

private def ref_38_19 : List ℕ := List.replicate 19 37
private theorem margin_38_19 : 0 < concreteMedium 38 19 ref_38_19 := by decide +kernel
theorem cert_38_19 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 19 r :=
  ⟨ref_38_19, by decide +kernel, by decide +kernel, margin_38_19⟩

private def ref_38_20 : List ℕ := List.replicate 18 37
private theorem margin_38_20 : 0 < concreteMedium 38 20 ref_38_20 := by decide +kernel
theorem cert_38_20 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 20 r :=
  ⟨ref_38_20, by decide +kernel, by decide +kernel, margin_38_20⟩

end KiwiLean.AuditC3
