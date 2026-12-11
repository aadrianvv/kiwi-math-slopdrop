import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_33_4 : List ℕ := List.replicate 29 32
private theorem margin_33_4 : 0 < concreteMedium 33 4 ref_33_4 := by decide +kernel
theorem cert_33_4 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 4 r :=
  ⟨ref_33_4, by decide +kernel, by decide +kernel, margin_33_4⟩

private def ref_33_5 : List ℕ := List.replicate 28 32
private theorem margin_33_5 : 0 < concreteMedium 33 5 ref_33_5 := by decide +kernel
theorem cert_33_5 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 5 r :=
  ⟨ref_33_5, by decide +kernel, by decide +kernel, margin_33_5⟩

private def ref_33_6 : List ℕ := List.replicate 27 32
private theorem margin_33_6 : 0 < concreteMedium 33 6 ref_33_6 := by decide +kernel
theorem cert_33_6 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 6 r :=
  ⟨ref_33_6, by decide +kernel, by decide +kernel, margin_33_6⟩

private def ref_33_7 : List ℕ := List.replicate 26 32
private theorem margin_33_7 : 0 < concreteMedium 33 7 ref_33_7 := by decide +kernel
theorem cert_33_7 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 7 r :=
  ⟨ref_33_7, by decide +kernel, by decide +kernel, margin_33_7⟩

private def ref_33_8 : List ℕ := List.replicate 25 32
private theorem margin_33_8 : 0 < concreteMedium 33 8 ref_33_8 := by decide +kernel
theorem cert_33_8 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 8 r :=
  ⟨ref_33_8, by decide +kernel, by decide +kernel, margin_33_8⟩

private def ref_33_9 : List ℕ := List.replicate 24 32
private theorem margin_33_9 : 0 < concreteMedium 33 9 ref_33_9 := by decide +kernel
theorem cert_33_9 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 9 r :=
  ⟨ref_33_9, by decide +kernel, by decide +kernel, margin_33_9⟩

private def ref_33_10 : List ℕ := List.replicate 23 32
private theorem margin_33_10 : 0 < concreteMedium 33 10 ref_33_10 := by decide +kernel
theorem cert_33_10 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 10 r :=
  ⟨ref_33_10, by decide +kernel, by decide +kernel, margin_33_10⟩

private def ref_33_11 : List ℕ := List.replicate 22 32
private theorem margin_33_11 : 0 < concreteMedium 33 11 ref_33_11 := by decide +kernel
theorem cert_33_11 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 11 r :=
  ⟨ref_33_11, by decide +kernel, by decide +kernel, margin_33_11⟩

end KiwiLean.AuditC3
