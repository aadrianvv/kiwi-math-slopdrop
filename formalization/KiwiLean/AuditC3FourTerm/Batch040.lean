import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_27_5 : List ℕ := List.replicate 22 26
private theorem margin_27_5 : 0 < concreteMedium 27 5 ref_27_5 := by decide +kernel
theorem cert_27_5 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 5 r :=
  ⟨ref_27_5, by decide +kernel, by decide +kernel, margin_27_5⟩

private def ref_27_6 : List ℕ := List.replicate 21 26
private theorem margin_27_6 : 0 < concreteMedium 27 6 ref_27_6 := by decide +kernel
theorem cert_27_6 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 6 r :=
  ⟨ref_27_6, by decide +kernel, by decide +kernel, margin_27_6⟩

private def ref_27_7 : List ℕ := List.replicate 20 26
private theorem margin_27_7 : 0 < concreteMedium 27 7 ref_27_7 := by decide +kernel
theorem cert_27_7 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 7 r :=
  ⟨ref_27_7, by decide +kernel, by decide +kernel, margin_27_7⟩

private def ref_27_8 : List ℕ := List.replicate 19 26
private theorem margin_27_8 : 0 < concreteMedium 27 8 ref_27_8 := by decide +kernel
theorem cert_27_8 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 8 r :=
  ⟨ref_27_8, by decide +kernel, by decide +kernel, margin_27_8⟩

private def ref_27_9 : List ℕ := List.replicate 18 26
private theorem margin_27_9 : 0 < concreteMedium 27 9 ref_27_9 := by decide +kernel
theorem cert_27_9 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 9 r :=
  ⟨ref_27_9, by decide +kernel, by decide +kernel, margin_27_9⟩

private def ref_27_10 : List ℕ := List.replicate 17 26
private theorem margin_27_10 : 0 < concreteMedium 27 10 ref_27_10 := by decide +kernel
theorem cert_27_10 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 10 r :=
  ⟨ref_27_10, by decide +kernel, by decide +kernel, margin_27_10⟩

private def ref_27_11 : List ℕ := List.replicate 16 26
private theorem margin_27_11 : 0 < concreteMedium 27 11 ref_27_11 := by decide +kernel
theorem cert_27_11 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 11 r :=
  ⟨ref_27_11, by decide +kernel, by decide +kernel, margin_27_11⟩

private def ref_27_12 : List ℕ := List.replicate 15 26
private theorem margin_27_12 : 0 < concreteMedium 27 12 ref_27_12 := by decide +kernel
theorem cert_27_12 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 12 r :=
  ⟨ref_27_12, by decide +kernel, by decide +kernel, margin_27_12⟩

end KiwiLean.AuditC3
