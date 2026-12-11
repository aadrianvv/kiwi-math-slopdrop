import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_39_31 : List ℕ := List.replicate 8 38
private theorem margin_39_31 : 0 < concreteMedium 39 31 ref_39_31 := by decide +kernel
theorem cert_39_31 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 31 r :=
  ⟨ref_39_31, by decide +kernel, by decide +kernel, margin_39_31⟩

private def ref_39_32 : List ℕ := List.replicate 7 38
private theorem margin_39_32 : 0 < concreteMedium 39 32 ref_39_32 := by decide +kernel
theorem cert_39_32 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 32 r :=
  ⟨ref_39_32, by decide +kernel, by decide +kernel, margin_39_32⟩

private def ref_39_33 : List ℕ := List.replicate 6 38
private theorem margin_39_33 : 0 < concreteMedium 39 33 ref_39_33 := by decide +kernel
theorem cert_39_33 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 33 r :=
  ⟨ref_39_33, by decide +kernel, by decide +kernel, margin_39_33⟩

private def ref_39_34 : List ℕ := List.replicate 5 38
private theorem margin_39_34 : 0 < concreteMedium 39 34 ref_39_34 := by decide +kernel
theorem cert_39_34 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 34 r :=
  ⟨ref_39_34, by decide +kernel, by decide +kernel, margin_39_34⟩

private def ref_39_35 : List ℕ := List.replicate 4 38
private theorem margin_39_35 : 0 < concreteMedium 39 35 ref_39_35 := by decide +kernel
theorem cert_39_35 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 35 r :=
  ⟨ref_39_35, by decide +kernel, by decide +kernel, margin_39_35⟩

private def ref_39_36 : List ℕ := List.replicate 3 38
private theorem margin_39_36 : 0 < concreteMedium 39 36 ref_39_36 := by decide +kernel
theorem cert_39_36 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 36 r :=
  ⟨ref_39_36, by decide +kernel, by decide +kernel, margin_39_36⟩

private def ref_39_37 : List ℕ := List.replicate 2 38
private theorem margin_39_37 : 0 < concreteMedium 39 37 ref_39_37 := by decide +kernel
theorem cert_39_37 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 37 r :=
  ⟨ref_39_37, by decide +kernel, by decide +kernel, margin_39_37⟩

private def ref_39_38 : List ℕ := List.replicate 1 38
private theorem margin_39_38 : 0 < concreteMedium 39 38 ref_39_38 := by decide +kernel
theorem cert_39_38 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 38 r :=
  ⟨ref_39_38, by decide +kernel, by decide +kernel, margin_39_38⟩

end KiwiLean.AuditC3
