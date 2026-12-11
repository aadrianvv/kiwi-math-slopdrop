import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_37_26 : List ℕ := List.replicate 11 36
private theorem margin_37_26 : 0 < concreteMedium 37 26 ref_37_26 := by decide +kernel
theorem cert_37_26 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 26 r :=
  ⟨ref_37_26, by decide +kernel, by decide +kernel, margin_37_26⟩

private def ref_37_27 : List ℕ := List.replicate 10 36
private theorem margin_37_27 : 0 < concreteMedium 37 27 ref_37_27 := by decide +kernel
theorem cert_37_27 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 27 r :=
  ⟨ref_37_27, by decide +kernel, by decide +kernel, margin_37_27⟩

private def ref_37_28 : List ℕ := List.replicate 9 36
private theorem margin_37_28 : 0 < concreteMedium 37 28 ref_37_28 := by decide +kernel
theorem cert_37_28 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 28 r :=
  ⟨ref_37_28, by decide +kernel, by decide +kernel, margin_37_28⟩

private def ref_37_29 : List ℕ := List.replicate 8 36
private theorem margin_37_29 : 0 < concreteMedium 37 29 ref_37_29 := by decide +kernel
theorem cert_37_29 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 29 r :=
  ⟨ref_37_29, by decide +kernel, by decide +kernel, margin_37_29⟩

private def ref_37_30 : List ℕ := List.replicate 7 36
private theorem margin_37_30 : 0 < concreteMedium 37 30 ref_37_30 := by decide +kernel
theorem cert_37_30 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 30 r :=
  ⟨ref_37_30, by decide +kernel, by decide +kernel, margin_37_30⟩

private def ref_37_31 : List ℕ := List.replicate 6 36
private theorem margin_37_31 : 0 < concreteMedium 37 31 ref_37_31 := by decide +kernel
theorem cert_37_31 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 31 r :=
  ⟨ref_37_31, by decide +kernel, by decide +kernel, margin_37_31⟩

private def ref_37_32 : List ℕ := List.replicate 5 36
private theorem margin_37_32 : 0 < concreteMedium 37 32 ref_37_32 := by decide +kernel
theorem cert_37_32 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 32 r :=
  ⟨ref_37_32, by decide +kernel, by decide +kernel, margin_37_32⟩

private def ref_37_33 : List ℕ := List.replicate 4 36
private theorem margin_37_33 : 0 < concreteMedium 37 33 ref_37_33 := by decide +kernel
theorem cert_37_33 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 33 r :=
  ⟨ref_37_33, by decide +kernel, by decide +kernel, margin_37_33⟩

end KiwiLean.AuditC3
