import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_33_12 : List ℕ := List.replicate 21 32
private theorem margin_33_12 : 0 < concreteMedium 33 12 ref_33_12 := by decide +kernel
theorem cert_33_12 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 12 r :=
  ⟨ref_33_12, by decide +kernel, by decide +kernel, margin_33_12⟩

private def ref_33_13 : List ℕ := List.replicate 20 32
private theorem margin_33_13 : 0 < concreteMedium 33 13 ref_33_13 := by decide +kernel
theorem cert_33_13 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 13 r :=
  ⟨ref_33_13, by decide +kernel, by decide +kernel, margin_33_13⟩

private def ref_33_14 : List ℕ := List.replicate 19 32
private theorem margin_33_14 : 0 < concreteMedium 33 14 ref_33_14 := by decide +kernel
theorem cert_33_14 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 14 r :=
  ⟨ref_33_14, by decide +kernel, by decide +kernel, margin_33_14⟩

private def ref_33_15 : List ℕ := List.replicate 18 32
private theorem margin_33_15 : 0 < concreteMedium 33 15 ref_33_15 := by decide +kernel
theorem cert_33_15 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 15 r :=
  ⟨ref_33_15, by decide +kernel, by decide +kernel, margin_33_15⟩

private def ref_33_16 : List ℕ := List.replicate 17 32
private theorem margin_33_16 : 0 < concreteMedium 33 16 ref_33_16 := by decide +kernel
theorem cert_33_16 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 16 r :=
  ⟨ref_33_16, by decide +kernel, by decide +kernel, margin_33_16⟩

private def ref_33_17 : List ℕ := List.replicate 16 32
private theorem margin_33_17 : 0 < concreteMedium 33 17 ref_33_17 := by decide +kernel
theorem cert_33_17 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 17 r :=
  ⟨ref_33_17, by decide +kernel, by decide +kernel, margin_33_17⟩

private def ref_33_18 : List ℕ := List.replicate 15 32
private theorem margin_33_18 : 0 < concreteMedium 33 18 ref_33_18 := by decide +kernel
theorem cert_33_18 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 18 r :=
  ⟨ref_33_18, by decide +kernel, by decide +kernel, margin_33_18⟩

private def ref_33_19 : List ℕ := List.replicate 14 32
private theorem margin_33_19 : 0 < concreteMedium 33 19 ref_33_19 := by decide +kernel
theorem cert_33_19 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 19 r :=
  ⟨ref_33_19, by decide +kernel, by decide +kernel, margin_33_19⟩

end KiwiLean.AuditC3
