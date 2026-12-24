import S0004ProbNoGain

/-! Companion to the global comparison: an iff for equality at a single
Steiner step, spelling out chord midpoints on *all* of the true projection,
including flat end faces. -/
namespace KiwiLean.S0004.Chords
open Set Filter MeasureTheory
open KiwiLean.S0004.IID KiwiLean.S0004.Global
noncomputable section

/-- The non-strict AF bound and the cluster's strictness, now with both
implications: a genuine affine chord graph is the only non-improving case.
Affine agreement merely on the open projection already implies agreement
on its flat faces by compactness, as `oblique_preserves` shows. -/
theorem directional_equality_iff (k:ℕ) (K:CartBody) (hk:volume (K:Set Cart)≠0) :
    polygonProb (k+4) (K:Set Cart)=polygonProb (k+4) (centered K:Set Cart) ↔
    ∃ a b:ℝ,∀x∈Ioo (leftEnd K) (rightEnd K),midChord (upper K) (negLower K) x=a*x+b := by
  constructor
  · intro eq
    obtain ⟨a,b,h⟩:=no_gain_gives_affine_reflection k K hk eq.ge
    refine ⟨a,b,fun x hx=>midpoint_of_oblique K a b h x ?_⟩
    rw [domain_eq];exact ⟨hx.1.le,hx.2.le⟩
  · rintro ⟨a,b,h⟩; exact affine_midpoint_iid_equal k K hk a b h

/-- The characterization includes every midpoint on the projection, even the
two attained end faces: no endpoint continuity of the profile is needed. -/
theorem directional_full_projection_iff (k:ℕ) (K:CartBody) (hk:volume (K:Set Cart)≠0) :
    polygonProb (k+4) (K:Set Cart)=polygonProb (k+4) (centered K:Set Cart) ↔
    ∃ a b:ℝ,∀x∈domain K,midChord (upper K) (negLower K) x=a*x+b := by
  constructor
  · intro h
    obtain ⟨a,b,href⟩ := no_gain_gives_affine_reflection k K hk h.ge
    exact ⟨a,b,midpoint_of_oblique K a b href⟩
  · rintro ⟨a,b,h⟩
    apply affine_midpoint_iid_equal k K hk a b
    intro x hx
    apply h
    rw [domain_eq]
    exact ⟨hx.1.le,hx.2.le⟩

/-- Literal directional theorem for every sample size and orthonormal chart of
every planar body. The left draw, centered-body draw and equality iff use the
same normalized iid event. -/
theorem every_direction_steiner (n:ℕ) (hn:4≤n) (K:PlanBody) (hk:0<AFEquality.bodyVolume K)
    (e : Plan≃ₗᵢ[ℝ]Plan) :
    let B := chartBody e K
    polygonProb n (B:Set Cart)≤polygonProb n (centered B:Set Cart) ∧
    (polygonProb n (B:Set Cart)=polygonProb n (centered B:Set Cart) ↔
       ∃a b:ℝ,∀x∈domain B,midChord (upper B) (negLower B) x=a*x+b) := by
  let B:=chartBody e K
  have hb:volume (B:Set Cart)≠0:=by
    change volume (chartBody e K:Set Cart)≠0
    rw [chart_volume]; intro h; simp [AFEquality.bodyVolume,measureReal_def,h] at hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hweak := iid_centered (m:=k+2) (by omega) B hb
  have hiff := directional_full_projection_iff k B hb
  simpa only [Nat.add_comm 4 k] using And.intro hweak hiff

#print axioms directional_equality_iff
#print axioms directional_full_projection_iff
#print axioms every_direction_steiner
end
end KiwiLean.S0004.Chords
