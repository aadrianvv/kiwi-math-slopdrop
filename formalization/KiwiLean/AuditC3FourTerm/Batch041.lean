import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_27_13 : List ℕ := List.replicate 14 26
private theorem margin_27_13 : 0 < concreteMedium 27 13 ref_27_13 := by decide +kernel
theorem cert_27_13 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 13 r :=
  ⟨ref_27_13, by decide +kernel, by decide +kernel, margin_27_13⟩

private def ref_27_14 : List ℕ := List.replicate 13 26
private theorem margin_27_14 : 0 < concreteMedium 27 14 ref_27_14 := by decide +kernel
theorem cert_27_14 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 14 r :=
  ⟨ref_27_14, by decide +kernel, by decide +kernel, margin_27_14⟩

private def ref_27_15 : List ℕ := List.replicate 12 26
private theorem margin_27_15 : 0 < concreteMedium 27 15 ref_27_15 := by decide +kernel
theorem cert_27_15 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 15 r :=
  ⟨ref_27_15, by decide +kernel, by decide +kernel, margin_27_15⟩

private def ref_27_16 : List ℕ := List.replicate 11 26
private theorem margin_27_16 : 0 < concreteMedium 27 16 ref_27_16 := by decide +kernel
theorem cert_27_16 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 16 r :=
  ⟨ref_27_16, by decide +kernel, by decide +kernel, margin_27_16⟩

private def ref_27_17 : List ℕ := List.replicate 10 26
private theorem margin_27_17 : 0 < concreteMedium 27 17 ref_27_17 := by decide +kernel
theorem cert_27_17 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 17 r :=
  ⟨ref_27_17, by decide +kernel, by decide +kernel, margin_27_17⟩

private def ref_27_18 : List ℕ := List.replicate 9 26
private theorem margin_27_18 : 0 < concreteMedium 27 18 ref_27_18 := by decide +kernel
theorem cert_27_18 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 18 r :=
  ⟨ref_27_18, by decide +kernel, by decide +kernel, margin_27_18⟩

private def ref_27_19 : List ℕ := List.replicate 8 26
private theorem margin_27_19 : 0 < concreteMedium 27 19 ref_27_19 := by decide +kernel
theorem cert_27_19 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 19 r :=
  ⟨ref_27_19, by decide +kernel, by decide +kernel, margin_27_19⟩

private def ref_27_20 : List ℕ := List.replicate 7 26
private theorem margin_27_20 : 0 < concreteMedium 27 20 ref_27_20 := by decide +kernel
theorem cert_27_20 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 20 r :=
  ⟨ref_27_20, by decide +kernel, by decide +kernel, margin_27_20⟩

end KiwiLean.AuditC3
