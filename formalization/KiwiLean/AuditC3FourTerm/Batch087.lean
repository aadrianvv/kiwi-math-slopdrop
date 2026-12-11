import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_38_29 : List ℕ := List.replicate 9 37
private theorem margin_38_29 : 0 < concreteMedium 38 29 ref_38_29 := by decide +kernel
theorem cert_38_29 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 29 r :=
  ⟨ref_38_29, by decide +kernel, by decide +kernel, margin_38_29⟩

private def ref_38_30 : List ℕ := List.replicate 8 37
private theorem margin_38_30 : 0 < concreteMedium 38 30 ref_38_30 := by decide +kernel
theorem cert_38_30 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 30 r :=
  ⟨ref_38_30, by decide +kernel, by decide +kernel, margin_38_30⟩

private def ref_38_31 : List ℕ := List.replicate 7 37
private theorem margin_38_31 : 0 < concreteMedium 38 31 ref_38_31 := by decide +kernel
theorem cert_38_31 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 31 r :=
  ⟨ref_38_31, by decide +kernel, by decide +kernel, margin_38_31⟩

private def ref_38_32 : List ℕ := List.replicate 6 37
private theorem margin_38_32 : 0 < concreteMedium 38 32 ref_38_32 := by decide +kernel
theorem cert_38_32 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 32 r :=
  ⟨ref_38_32, by decide +kernel, by decide +kernel, margin_38_32⟩

private def ref_38_33 : List ℕ := List.replicate 5 37
private theorem margin_38_33 : 0 < concreteMedium 38 33 ref_38_33 := by decide +kernel
theorem cert_38_33 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 33 r :=
  ⟨ref_38_33, by decide +kernel, by decide +kernel, margin_38_33⟩

private def ref_38_34 : List ℕ := List.replicate 4 37
private theorem margin_38_34 : 0 < concreteMedium 38 34 ref_38_34 := by decide +kernel
theorem cert_38_34 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 34 r :=
  ⟨ref_38_34, by decide +kernel, by decide +kernel, margin_38_34⟩

private def ref_38_35 : List ℕ := List.replicate 3 37
private theorem margin_38_35 : 0 < concreteMedium 38 35 ref_38_35 := by decide +kernel
theorem cert_38_35 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 35 r :=
  ⟨ref_38_35, by decide +kernel, by decide +kernel, margin_38_35⟩

private def ref_38_36 : List ℕ := List.replicate 2 37
private theorem margin_38_36 : 0 < concreteMedium 38 36 ref_38_36 := by decide +kernel
theorem cert_38_36 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 36 r :=
  ⟨ref_38_36, by decide +kernel, by decide +kernel, margin_38_36⟩

end KiwiLean.AuditC3
