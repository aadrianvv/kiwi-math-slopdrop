import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_20_14 : List ℕ := List.replicate 6 19
private theorem margin_20_14 : 0 < concreteMedium 20 14 ref_20_14 := by decide +kernel
theorem cert_20_14 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 14 r :=
  ⟨ref_20_14, by decide +kernel, by decide +kernel, margin_20_14⟩

private def ref_20_15 : List ℕ := List.replicate 5 19
private theorem margin_20_15 : 0 < concreteMedium 20 15 ref_20_15 := by decide +kernel
theorem cert_20_15 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 15 r :=
  ⟨ref_20_15, by decide +kernel, by decide +kernel, margin_20_15⟩

private def ref_20_16 : List ℕ := List.replicate 4 19
private theorem margin_20_16 : 0 < concreteMedium 20 16 ref_20_16 := by decide +kernel
theorem cert_20_16 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 16 r :=
  ⟨ref_20_16, by decide +kernel, by decide +kernel, margin_20_16⟩

private def ref_20_17 : List ℕ := List.replicate 3 19
private theorem margin_20_17 : 0 < concreteMedium 20 17 ref_20_17 := by decide +kernel
theorem cert_20_17 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 17 r :=
  ⟨ref_20_17, by decide +kernel, by decide +kernel, margin_20_17⟩

private def ref_20_18 : List ℕ := List.replicate 2 19
private theorem margin_20_18 : 0 < concreteMedium 20 18 ref_20_18 := by decide +kernel
theorem cert_20_18 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 18 r :=
  ⟨ref_20_18, by decide +kernel, by decide +kernel, margin_20_18⟩

private def ref_20_19 : List ℕ := List.replicate 1 19
private theorem margin_20_19 : 0 < concreteMedium 20 19 ref_20_19 := by decide +kernel
theorem cert_20_19 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 19 r :=
  ⟨ref_20_19, by decide +kernel, by decide +kernel, margin_20_19⟩

private def ref_21_0 : List ℕ := List.replicate 21 4
private theorem margin_21_0 : 0 < concreteMedium 21 0 ref_21_0 := by decide +kernel
theorem cert_21_0 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 0 r :=
  ⟨ref_21_0, by decide +kernel, by decide +kernel, margin_21_0⟩

private def ref_21_1 : List ℕ := List.replicate 16 4 ++ List.replicate 4 20
private theorem margin_21_1 : 0 < concreteMedium 21 1 ref_21_1 := by decide +kernel
theorem cert_21_1 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 1 r :=
  ⟨ref_21_1, by decide +kernel, by decide +kernel, margin_21_1⟩

end KiwiLean.AuditC3
