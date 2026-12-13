import KiwiLean.P6b.MultipartiteAsymptotic
import KiwiLean.P6b.ColorSlots
import KiwiLean.P6b.SpreadRestore

/-! Uniform small fixed degree fraction for an arbitrarily prescribed
chamber loss C>1. The reference order N need not be the base order. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Chamber Finset Filter
open scoped Topology Classical
noncomputable section

theorem chamber_scale (I : Type) [Fintype I] [LinearOrder I] [Nonempty I]
    {C a : ℝ} (hC : 1 < C) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (c : V → I),
      (∀ i, a*n ≤ ((colorPart c i).card:ℝ)) →
      (∀ x, ((crossMiss G c x).card:ℝ) ≤ δ*n) →
      gridVolume G ≤ C * productWeight (fun i ↦ (colorPart c i).card) (Fintype.card V) := by
  let Good (n D : ℕ) := ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (c : V → I),
      (∀ i, a*n ≤ ((colorPart c i).card:ℝ)) →
      (∀ x, (crossMiss G c x).card ≤ D) →
      gridVolume G ≤ C * productWeight (fun i ↦ (colorPart c i).card) (Fintype.card V)
  suffices hh : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Good n ⌊δ*n⌋₊ by
    obtain ⟨δ,hδ,he⟩ := hh
    refine ⟨δ,hδ,?_⟩
    filter_upwards [he] with n hn
    intro V _ _ G c hm hc
    exact hn V G c hm (fun x ↦ Nat.le_floor (hc x))
  by_contra! hf
  let d (j : ℕ) := (1:ℝ)/((j:ℝ)+1)
  have hd (j : ℕ) : 0 < d j := by unfold d; positivity
  have hex (j : ℕ) : ∃ n : ℕ, ¬ Good n ⌊d j*n⌋₊ ∧ j+1 ≤ n :=
    ((hf (d j) (hd j)).and_eventually (eventually_ge_atTop (j+1))).exists
  choose N hN using hex
  have hn : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop b] with j hj
    exact hj.trans ((Nat.le_succ j).trans (hN j).2)
  let D (j : ℕ) := ⌊d j*N j⌋₊
  have hD : Tendsto (fun j ↦ (D j:ℝ)/N j) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) ?_ (show Tendsto d atTop (𝓝 0) from
      tendsto_one_div_add_atTop_nhds_zero_nat)
    · intro j
      have hp : 0 < (N j:ℝ) := Nat.cast_pos.mpr ((Nat.succ_pos j).trans_le (hN j).2)
      exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (hd j).le hp.le))
  obtain ⟨ε,hε,hgood⟩ := multipartite_uniform I ha hn hD
  obtain ⟨j,hj,hsmall⟩ := (hgood.and (hε.eventually_lt_const (sub_pos.mpr hC))).exists
  apply (hN j).1
  intro V _ _ G c hm hc
  have h := hj.2 (colorSlots c) (colorSlots_missing G c (D j) hc) hm
  refine h.trans ?_
  unfold productWeight
  rw [← mul_div_assoc,mul_comm C]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [hsmall]) (by positivity)) (by positivity)

#print axioms chamber_scale
end
end KiwiLean.P6b.Fibers
