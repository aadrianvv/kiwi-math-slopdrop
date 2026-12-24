import KiwiLean.P6b.TwoPartCommon
import KiwiLean.P6b.ProbeFrame
import KiwiLean.P6b.TwoPartSlice

/-! Translate the coordinatewise conclusions of the repair into the
uniform finite estimates used by the two objective-specific bounds. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

theorem touch_bound {V X A : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : X ⊕ A ≃ V) (a : A) (T : Finset X)
    (hT : ∀ w ∈ T, G.Adj (returned e a) (baseMap e w)) :
    (T.card:ℝ) ≤ (1-nonadjFrac G (returned e a))*Fintype.card V := by
  let v := returned e a
  have hh : T.card ≤ (univ.filter (G.Adj v)).card := by
    apply card_le_card_of_injOn (baseMap e)
    · exact fun w hw ↦ mem_filter.mpr ⟨mem_univ _,hT w hw⟩
    · exact (baseMap e).injective.injOn
  have hc := card_filter_add_card_filter_not (s := univ) (G.Adj v)
  rw [card_univ] at hc
  have hpos : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨v⟩)
  change _ ≤ (1-nonadjFrac G v)*Fintype.card V
  rw [nonadjFrac,sub_mul,one_mul,div_mul_cancel₀ _ hpos.ne']
  unfold TightLaw.absent
  rw [sum_boole,le_sub_iff_add_le]
  exact_mod_cast (Nat.add_le_add_right hh _).trans_eq hc

variable {A : Type} [Fintype A] {V X : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Fintype (X j)]
  {p ρ σ δ : ℝ} {H : ℝ → ℝ} {c : ∀ j, V j → Bool}

theorem core_top (e : ∀ j, X j ⊕ A ≃ V j)
    (hn : Tendsto (fun j ↦ Fintype.card (V j)) atTop atTop) :
    Tendsto (fun j ↦ Fintype.card (X j)) atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [hn.eventually (eventually_ge_atTop (n+Fintype.card A))] with j hj
  rw [← restored_card (e j)] at hj
  exact Nat.le_of_add_le_add_right hj

theorem core_mass (e : ∀ j, X j ⊕ A ≃ V j) (c : ∀ j, V j → Bool)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop)
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass 1 p true i))) :
    Tendsto (fun j ↦ partMass (c j ∘ baseMap (e j)) true) atTop (𝓝 (smallMass 1 p)) := by
  have hv : Tendsto (fun j ↦ (Fintype.card (X j):ℝ)/Fintype.card (V j))
      atTop (𝓝 1) := by
    have hh := (hn.const_div_atTop (Fintype.card A:ℝ)).const_sub 1
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    rw [split_card (e j),sub_div,div_self hj.ne']
  have hh := (base_masses e c hn hm true).div hv one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  exact div_div_div_cancel_right₀ hj.ne' _ _

variable [∀ j, DecidableEq (V j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj]

theorem regular_core (h : Near 1 H p true ρ σ G c) (e : ∀ j, X j ⊕ A ≃ V j)
    (hδ : 0 < δ)
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      (δ/2)*Fintype.card (V j))
    (ht : ∀ a, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) a)) atTop (𝓝 1)) :
    ∀ᶠ j in atTop, (∀ w, ((crossMiss ((G j).comap (baseMap (e j)))
      (c j ∘ baseMap (e j)) w).card:ℝ) ≤ δ*Fintype.card (X j)) ∧ SmallTouch (G j) (e j) δ := by
  have he : ∀ᶠ j in atTop, ∀ a, 1-δ/2 < nonadjFrac (G j) (returned (e j) a) :=
    eventually_all.mpr fun a ↦ (ht a).eventually_const_lt (sub_lt_self 1 (half_pos hδ))
  filter_upwards [hc,he,h.hn.eventually (eventually_gt_atTop (2*(Fintype.card A:ℝ)))]
    with j hj hu hn
  have hh : δ/2*Fintype.card (V j) ≤ δ*Fintype.card (X j) := by
    rw [split_card (e j)]
    linarith only [mul_le_mul_of_nonneg_left hn.le hδ.le]
  constructor
  · intro w
    exact (Nat.cast_le.mpr (cross_base (G j) (e j) (c j) w)).trans ((hj w).trans hh)
  · intro a T hT
    exact (touch_bound (G j) (e j) a T hT).trans
      ((mul_le_mul_of_nonneg_right (by linarith only [hu a]) (Nat.cast_nonneg _)).trans hh)

#print axioms touch_bound
#print axioms core_mass
#print axioms regular_core
end
end KiwiLean.P6b.TwoPart
