import KiwiLean.P5e.TileForcing

/-! Any intermediate value in the global image must occur strictly
between the selected endpoints. The outer piece need only preserve the
graph up to the two scalar dilations and a common translation. -/
namespace KiwiLean.P5e.Spatial
noncomputable section

theorem Realized.of_order {T : Type*} [LinearOrder T] {E : Set T}
    {Y : T → ℝ} {f : ℝ → ℝ} {X : ℝ → Plane} {τ : T → ℝ} {l r : T}
    {ρ β : ℝ} {z : Plane}
    (hy : MonotoneOn Y E) (hl : l ∈ E) (hr : r ∈ E)
    (ht : StrictMonoOn τ (E ∩ Set.Ioo l r)) (hp : 0 < ρ)
    (hx : ∀ t ∈ E, l < t → t < r → 0 ≤ τ t ∧ τ t ≤ 1 ∧
      (X (τ t)).1 = z.1 + ρ*Y t ∧ (X (τ t)).2 = z.2 + β*f (Y t)) :
    Realized X (Y '' E) f (Y l) (Y r) ρ β z := by
  refine ⟨τ '' (E ∩ Set.Ioo l r),?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht',rfl⟩ h
    have hu : s ≤ t := le_of_not_gt fun h' ↦ (ht ht' hs h').not_ge h
    change (X (τ s)).1 ≤ (X (τ t)).1
    rw [(hx s hs.1 hs.2.1 hs.2.2).2.2.1,(hx t ht'.1 ht'.2.1 ht'.2.2).2.2.1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy hs.1 ht'.1 hu) hp.le)
  · rintro _ ⟨t,hte,rfl⟩ ha hb
    have ht₁ : l < t := lt_of_not_ge fun h ↦ ha.not_ge (hy hte hl h)
    have ht₂ : t < r := lt_of_not_ge fun h ↦ hb.not_ge (hy hr hte h)
    exact ⟨τ t,⟨t,⟨hte,ht₁,ht₂⟩,rfl⟩,hx t hte ht₁ ht₂⟩

#print axioms Realized.of_order
end
end KiwiLean.P5e.Spatial