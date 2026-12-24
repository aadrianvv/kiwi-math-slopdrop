import KiwiLean.R411.ContactSpacing

/-! # Reduction to existence of a single alternating frozen function

The hypothesis is independent of k and contains no interpolation
formulas, pointwise derivative estimates, or ordering between the
contact points and the knots. It suffices to realize n+m contacts
and m changes of slope in the top jet after the frozen segment.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set

variable {n k : ℕ} {L b τ : ℝ}

theorem Alternant.pairs (hn : 2 ≤ n) (hL : 2 ≤ L) (hb : b ∈ Ioc (0:ℝ) (7/15))
    (h : Alternant n L b) : Pairs n L b := by
  classical
  obtain ⟨G,l,m,Y,hg,hl,sat,hm,ho,hc⟩ := h
  have hs (i : ℕ) (hi : i < n) : grid ((i:ℝ)/n) ≤ Y i :=
    contact_spacing hL hg.1 hl hm ho hc hi
  have hh : b ≤ Y (n-1) := by
    refine le_trans ?_ (hs _ (by omega))
    have hu : ((n-1:ℕ):ℝ)/n ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le n 1)⟩
    have h₀ : (0.5:ℝ) ≤ ((n-1:ℕ):ℝ)/n := by
      rw [le_div_iff₀ (by positivity),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
    exact (le_min le_rfl (show b ≤ 4.4*(((n-1:ℕ):ℝ)/n)^2 by nlinarith [hb.2])).trans
      ((grid_lower hu hb.2).trans (min_le_right _ _))
  have he : ∃ i, b ≤ Y i := ⟨n-1,hh⟩
  let q := Nat.find he
  have hq : q < n := by
    exact (Nat.find_min' he hh).trans_lt (by omega)
  have loc : Locations n m q b l Y := ⟨hq,hm,ho,
    fun i hi => lt_of_not_ge (Nat.find_min he hi),Nat.find_spec he,
    fun i hi => hs i (hi.trans hq)⟩
  intro F hf
  exact ⟨G,hg,fun _ hr => perturb_initial hg hf hb.1.le hl hr loc sat hc⟩

theorem karlin_of_alternant (hk : 38 ≤ k) (hr : 26 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hτ : Spline.sigma n ≤ τ)
    (h : ∀ L : ℝ, 2 ≤ L → ∀ b ∈ Ioc (0:ℝ) (7/15), Alternant n L b) :
    Karlin n k τ := by
  apply karlin_of_pairs hk hr range hτ
  exact fun L hL b hb => (h L hL b hb).pairs (by omega) hL hb

#print axioms karlin_of_alternant
end KiwiLean.R411.Collar
