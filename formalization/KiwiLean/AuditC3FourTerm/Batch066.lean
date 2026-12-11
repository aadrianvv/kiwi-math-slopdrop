import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_34_3 : List ℕ := List.replicate 12 9 ++ List.replicate 19 33
private theorem margin_34_3 : 0 < concreteMedium 34 3 ref_34_3 := by decide +kernel
theorem cert_34_3 : ∃ r : List ℕ, r.length = 31 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 3 r :=
  ⟨ref_34_3, by decide +kernel, by decide +kernel, margin_34_3⟩

private def ref_34_4 : List ℕ := List.replicate 30 33
private theorem margin_34_4 : 0 < concreteMedium 34 4 ref_34_4 := by decide +kernel
theorem cert_34_4 : ∃ r : List ℕ, r.length = 30 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 4 r :=
  ⟨ref_34_4, by decide +kernel, by decide +kernel, margin_34_4⟩

private def ref_34_5 : List ℕ := List.replicate 29 33
private theorem margin_34_5 : 0 < concreteMedium 34 5 ref_34_5 := by decide +kernel
theorem cert_34_5 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 5 r :=
  ⟨ref_34_5, by decide +kernel, by decide +kernel, margin_34_5⟩

private def ref_34_6 : List ℕ := List.replicate 28 33
private theorem margin_34_6 : 0 < concreteMedium 34 6 ref_34_6 := by decide +kernel
theorem cert_34_6 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 6 r :=
  ⟨ref_34_6, by decide +kernel, by decide +kernel, margin_34_6⟩

private def ref_34_7 : List ℕ := List.replicate 27 33
private theorem margin_34_7 : 0 < concreteMedium 34 7 ref_34_7 := by decide +kernel
theorem cert_34_7 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 7 r :=
  ⟨ref_34_7, by decide +kernel, by decide +kernel, margin_34_7⟩

private def ref_34_8 : List ℕ := List.replicate 26 33
private theorem margin_34_8 : 0 < concreteMedium 34 8 ref_34_8 := by decide +kernel
theorem cert_34_8 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 8 r :=
  ⟨ref_34_8, by decide +kernel, by decide +kernel, margin_34_8⟩

private def ref_34_9 : List ℕ := List.replicate 25 33
private theorem margin_34_9 : 0 < concreteMedium 34 9 ref_34_9 := by decide +kernel
theorem cert_34_9 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 9 r :=
  ⟨ref_34_9, by decide +kernel, by decide +kernel, margin_34_9⟩

private def ref_34_10 : List ℕ := List.replicate 24 33
private theorem margin_34_10 : 0 < concreteMedium 34 10 ref_34_10 := by decide +kernel
theorem cert_34_10 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 10 r :=
  ⟨ref_34_10, by decide +kernel, by decide +kernel, margin_34_10⟩

end KiwiLean.AuditC3
