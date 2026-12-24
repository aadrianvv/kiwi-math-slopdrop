import KiwiLean.P5e.TileTrack

/-! Choose the tolerance after the spatial magnification bound L,
uniform over the location, scale and orientation-preserving translations.
M bounds the vertical/horizontal aspect ratio. -/
namespace KiwiLean.P5e.Spatial.Tile
noncomputable section

theorem forcing {w ε L M : ℝ} (hw : 0 < w) (hε : 0 < ε) (hL : 0 < L) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {I : Tile} {S : Set ℝ} {f : ℝ → ℝ} {X : ℝ → Plane} {z : Plane}
        {a b ρ β : ℝ}, Short f → I.lo ≤ a → b ≤ I.hi → 2*w ≤ ρ*(b-a) →
        0 < ρ → 0 < β → β ≤ M*ρ → ρ*I.len ≤ L →
        Realized X S f a b ρ β z → ¬ segmentTest w ε X → I.Bad S f δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (w/ε)
  have hn' := (div_pos hw hε).trans hn
  have hn₀ : 0 < n := by exact_mod_cast hn'
  have hm : w/n ≤ ε := by
    rw [div_le_iff₀ hn',mul_comm]
    exact ((div_lt_iff₀ hε).mp hn).le
  let δ := min 1 (min ((w/n)/L) (ε/(2*M*L)))
  have hd : 0 < δ := by unfold δ; positivity
  have hb : δ ≤ (w/n)/L ∧ δ ≤ ε/(2*M*L) := le_min_iff.mp
    (show δ ≤ min ((w/n)/L) (ε/(2*M*L)) from min_le_right _ _)
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  intro I S f X z a b ρ β hf hl hu hs hp hq hr ht hx htest
  by_contra hg
  let D := w/ρ
  have he : ρ*D = w := mul_div_cancel₀ _ hp.ne'
  have hw' : 0 < D := div_pos hw hp
  have hs' : a + 2*D ≤ b := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hs,he]
  have hi : δ * (ρ*I.len) ≤ δ*L := mul_le_mul_of_nonneg_left ht hd.le
  have he' : δ*I.len ≤ D/n := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_div_assoc,he,mul_left_comm]
    exact hi.trans ((le_div_iff₀ hL).mp hb.1)
  have hv : β*(2*(δ*I.len)) ≤ ε := by
    have := I.pos
    calc
      _ ≤ M*ρ*(2*(δ*I.len)) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = 2*M*(δ*(ρ*I.len)) := by ring
      _ ≤ 2*M*(δ*L) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = δ*(2*M*L) := by ring
      _ ≤ ε := (le_div_iff₀ (by positivity : 0 < 2*M*L)).mp hb.2
  have h := track hf hg hl hu hs' hn₀ hw' he' hx hp hq (by rw [he]; exact hm) hv
  rw [he] at h
  exact htest h

#print axioms forcing
end
end KiwiLean.P5e.Spatial.Tile