import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_21_10 : List ℕ := List.replicate 11 20
private theorem margin_21_10 : 0 < concreteMedium 21 10 ref_21_10 := by decide +kernel
theorem cert_21_10 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 10 r :=
  ⟨ref_21_10, by decide +kernel, by decide +kernel, margin_21_10⟩

private def ref_21_11 : List ℕ := List.replicate 10 20
private theorem margin_21_11 : 0 < concreteMedium 21 11 ref_21_11 := by decide +kernel
theorem cert_21_11 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 11 r :=
  ⟨ref_21_11, by decide +kernel, by decide +kernel, margin_21_11⟩

private def ref_21_12 : List ℕ := List.replicate 9 20
private theorem margin_21_12 : 0 < concreteMedium 21 12 ref_21_12 := by decide +kernel
theorem cert_21_12 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 12 r :=
  ⟨ref_21_12, by decide +kernel, by decide +kernel, margin_21_12⟩

private def ref_21_13 : List ℕ := List.replicate 8 20
private theorem margin_21_13 : 0 < concreteMedium 21 13 ref_21_13 := by decide +kernel
theorem cert_21_13 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 13 r :=
  ⟨ref_21_13, by decide +kernel, by decide +kernel, margin_21_13⟩

private def ref_21_14 : List ℕ := List.replicate 7 20
private theorem margin_21_14 : 0 < concreteMedium 21 14 ref_21_14 := by decide +kernel
theorem cert_21_14 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 14 r :=
  ⟨ref_21_14, by decide +kernel, by decide +kernel, margin_21_14⟩

private def ref_21_15 : List ℕ := List.replicate 6 20
private theorem margin_21_15 : 0 < concreteMedium 21 15 ref_21_15 := by decide +kernel
theorem cert_21_15 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 15 r :=
  ⟨ref_21_15, by decide +kernel, by decide +kernel, margin_21_15⟩

private def ref_21_16 : List ℕ := List.replicate 5 20
private theorem margin_21_16 : 0 < concreteMedium 21 16 ref_21_16 := by decide +kernel
theorem cert_21_16 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 16 r :=
  ⟨ref_21_16, by decide +kernel, by decide +kernel, margin_21_16⟩

private def ref_21_17 : List ℕ := List.replicate 4 20
private theorem margin_21_17 : 0 < concreteMedium 21 17 ref_21_17 := by decide +kernel
theorem cert_21_17 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 17 r :=
  ⟨ref_21_17, by decide +kernel, by decide +kernel, margin_21_17⟩

end KiwiLean.AuditC3
