import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_33_20 : List ℕ := List.replicate 13 32
private theorem margin_33_20 : 0 < concreteMedium 33 20 ref_33_20 := by decide +kernel
theorem cert_33_20 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 20 r :=
  ⟨ref_33_20, by decide +kernel, by decide +kernel, margin_33_20⟩

private def ref_33_21 : List ℕ := List.replicate 12 32
private theorem margin_33_21 : 0 < concreteMedium 33 21 ref_33_21 := by decide +kernel
theorem cert_33_21 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 21 r :=
  ⟨ref_33_21, by decide +kernel, by decide +kernel, margin_33_21⟩

private def ref_33_22 : List ℕ := List.replicate 11 32
private theorem margin_33_22 : 0 < concreteMedium 33 22 ref_33_22 := by decide +kernel
theorem cert_33_22 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 22 r :=
  ⟨ref_33_22, by decide +kernel, by decide +kernel, margin_33_22⟩

private def ref_33_23 : List ℕ := List.replicate 10 32
private theorem margin_33_23 : 0 < concreteMedium 33 23 ref_33_23 := by decide +kernel
theorem cert_33_23 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 23 r :=
  ⟨ref_33_23, by decide +kernel, by decide +kernel, margin_33_23⟩

private def ref_33_24 : List ℕ := List.replicate 9 32
private theorem margin_33_24 : 0 < concreteMedium 33 24 ref_33_24 := by decide +kernel
theorem cert_33_24 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 24 r :=
  ⟨ref_33_24, by decide +kernel, by decide +kernel, margin_33_24⟩

private def ref_33_25 : List ℕ := List.replicate 8 32
private theorem margin_33_25 : 0 < concreteMedium 33 25 ref_33_25 := by decide +kernel
theorem cert_33_25 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 25 r :=
  ⟨ref_33_25, by decide +kernel, by decide +kernel, margin_33_25⟩

private def ref_33_26 : List ℕ := List.replicate 7 32
private theorem margin_33_26 : 0 < concreteMedium 33 26 ref_33_26 := by decide +kernel
theorem cert_33_26 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 26 r :=
  ⟨ref_33_26, by decide +kernel, by decide +kernel, margin_33_26⟩

private def ref_33_27 : List ℕ := List.replicate 6 32
private theorem margin_33_27 : 0 < concreteMedium 33 27 ref_33_27 := by decide +kernel
theorem cert_33_27 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 27 r :=
  ⟨ref_33_27, by decide +kernel, by decide +kernel, margin_33_27⟩

end KiwiLean.AuditC3
