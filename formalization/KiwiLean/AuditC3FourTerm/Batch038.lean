import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_26_15 : List ℕ := List.replicate 11 25
private theorem margin_26_15 : 0 < concreteMedium 26 15 ref_26_15 := by decide +kernel
theorem cert_26_15 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 15 r :=
  ⟨ref_26_15, by decide +kernel, by decide +kernel, margin_26_15⟩

private def ref_26_16 : List ℕ := List.replicate 10 25
private theorem margin_26_16 : 0 < concreteMedium 26 16 ref_26_16 := by decide +kernel
theorem cert_26_16 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 16 r :=
  ⟨ref_26_16, by decide +kernel, by decide +kernel, margin_26_16⟩

private def ref_26_17 : List ℕ := List.replicate 9 25
private theorem margin_26_17 : 0 < concreteMedium 26 17 ref_26_17 := by decide +kernel
theorem cert_26_17 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 17 r :=
  ⟨ref_26_17, by decide +kernel, by decide +kernel, margin_26_17⟩

private def ref_26_18 : List ℕ := List.replicate 8 25
private theorem margin_26_18 : 0 < concreteMedium 26 18 ref_26_18 := by decide +kernel
theorem cert_26_18 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 18 r :=
  ⟨ref_26_18, by decide +kernel, by decide +kernel, margin_26_18⟩

private def ref_26_19 : List ℕ := List.replicate 7 25
private theorem margin_26_19 : 0 < concreteMedium 26 19 ref_26_19 := by decide +kernel
theorem cert_26_19 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 19 r :=
  ⟨ref_26_19, by decide +kernel, by decide +kernel, margin_26_19⟩

private def ref_26_20 : List ℕ := List.replicate 6 25
private theorem margin_26_20 : 0 < concreteMedium 26 20 ref_26_20 := by decide +kernel
theorem cert_26_20 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 20 r :=
  ⟨ref_26_20, by decide +kernel, by decide +kernel, margin_26_20⟩

private def ref_26_21 : List ℕ := List.replicate 5 25
private theorem margin_26_21 : 0 < concreteMedium 26 21 ref_26_21 := by decide +kernel
theorem cert_26_21 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 21 r :=
  ⟨ref_26_21, by decide +kernel, by decide +kernel, margin_26_21⟩

private def ref_26_22 : List ℕ := List.replicate 4 25
private theorem margin_26_22 : 0 < concreteMedium 26 22 ref_26_22 := by decide +kernel
theorem cert_26_22 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 22 r :=
  ⟨ref_26_22, by decide +kernel, by decide +kernel, margin_26_22⟩

end KiwiLean.AuditC3
