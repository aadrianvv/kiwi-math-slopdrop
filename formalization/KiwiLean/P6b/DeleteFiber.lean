import KiwiLean.P6a.GridVolume
import Mathlib

/-! Mesh version of the elementary projection and fiber bounds. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Remaining (u : V) := {v : V // v ≠ u}

def restrictLabel (u : V) (x : V → ℕ) : Remaining u → ℕ :=
  fun v ↦ x v.val

theorem restrictLabel_mem (G : SimpleGraph V) (u : V) {K : ℕ} {x : V → ℕ}
    (hx : x ∈ grid G K) : restrictLabel u x ∈ grid (dropVertex G u) K := by
  apply mem_grid.mpr
  intro S hS
  have H : G.IsClique ((S.map ⟨Subtype.val,Subtype.val_injective⟩ : Finset V) : Set V) := by
    intro a ha b hb hab
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp (show a ∈ S.map _ from ha)
    obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp (show b ∈ S.map _ from hb)
    exact hS ha' hb' (fun h ↦ hab (congrArg Subtype.val h))
  simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, restrictLabel] using
    (mem_grid.mp hx _ H)

omit [Fintype V] in
theorem restrictLabel_injective (u : V) :
    Function.Injective (fun x : V → ℕ ↦ (restrictLabel u x,x u)) := by
  intro x y h
  funext v
  by_cases hv : v=u
  · subst v
    exact congrArg Prod.snd h
  · exact congrFun (congrArg Prod.fst h) (⟨v,hv⟩ : Remaining u)

theorem grid_card_dropVertex (G : SimpleGraph V) (u : V) (K : ℕ) :
    (grid G K).card ≤ (grid (dropVertex G u) K).card * (K+1) := by
  rw [← Finset.card_range (K+1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun x : V → ℕ ↦ (restrictLabel u x,x u))
  · intro x hx
    refine Finset.mem_product.mpr ⟨restrictLabel_mem G u hx, Finset.mem_range.mpr ?_⟩
    apply Nat.lt_succ_of_le
    simpa only [Finset.sum_singleton] using (mem_grid.mp hx {u} (by simp))
  · exact (restrictLabel_injective u).injOn

/-- Fibers over exceptional base labels are bounded by the full cube.
All other fibers use the supplied cap on the returning coordinate. -/
theorem grid_card_dropVertex_cap (G : SimpleGraph V) (u : V) (K C : ℕ)
    (bad : Finset (Remaining u → ℕ))
    (hcap : ∀ x ∈ grid G K, restrictLabel u x ∈ bad ∨ x u ≤ C) :
    (grid G K).card ≤ bad.card * (K+1) + (grid (dropVertex G u) K).card * (C+1) := by
  let A := bad ×ˢ range (K+1)
  let B := grid (dropVertex G u) K ×ˢ range (C+1)
  have hc : (grid G K).card ≤ (A ∪ B).card := by
    apply Finset.card_le_card_of_injOn (fun x : V → ℕ ↦ (restrictLabel u x,x u))
    · intro x hx
      rcases hcap x hx with hb | hc
      · apply mem_union_left
        refine mem_product.mpr ⟨hb,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
        simpa only [Finset.sum_singleton] using (mem_grid.mp hx {u} (by simp))
      · apply mem_union_right
        exact mem_product.mpr ⟨restrictLabel_mem G u hx,mem_range.mpr (Nat.lt_succ_of_le hc)⟩
    · exact (restrictLabel_injective u).injOn
  exact hc.trans (by simpa only [A,B,card_product,card_range] using card_union_le A B)


/-- A point of the projected body has at most a unit-length fiber. -/
theorem gridVolume_dropVertex (G : SimpleGraph V) (u : V) :
    gridVolume G ≤ gridVolume (dropVertex G u) := by
  let W := Remaining u
  have hcard : Fintype.card V = Fintype.card W + 1 := by
    dsimp [W, Remaining]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  have hR := (gridVolume_limit (dropVertex G u)).mul h1
  rw [mul_one] at hR
  apply le_of_tendsto_of_tendsto (gridVolume_limit G) hR
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have H : ((grid G K).card : ℝ) ≤ ((grid (dropVertex G u) K).card : ℝ) * ((K:ℝ)+1) := by
    exact_mod_cast grid_card_dropVertex G u K
  rw [hcard,pow_succ]
  calc
    _ ≤ ((grid (dropVertex G u) K).card : ℝ) * ((K:ℝ)+1) /
        ((K:ℝ)^Fintype.card W * K) := div_le_div_of_nonneg_right H (by positivity)
    _ = _ := by field_simp; rfl

/-- A one-vertex upper bound after separating off the exceptional
projected volume. The cap may come from rounding a real threshold. -/
theorem gridVolume_dropVertex_cap (G : SimpleGraph V) (u : V)
    (C : ℕ → ℕ) (bad : ℕ → Finset (Remaining u → ℕ)) {z E : ℝ}
    (hC : Tendsto (fun K : ℕ ↦ ((C K : ℝ)+1) / (K:ℝ)) atTop (𝓝 z))
    (hbad : Tendsto (fun K : ℕ ↦ ((bad K).card : ℝ) / (K:ℝ)^Fintype.card (Remaining u))
      atTop (𝓝 E))
    (hcap : ∀ K, ∀ x ∈ grid G K, restrictLabel u x ∈ bad K ∨ x u ≤ C K) :
    gridVolume G ≤ E + gridVolume (dropVertex G u) * z := by
  let W := Remaining u
  have hcard : Fintype.card V = Fintype.card W + 1 := by
    dsimp [W, Remaining]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  have ht := (hbad.mul h1).add ((gridVolume_limit (dropVertex G u)).mul hC)
  rw [mul_one] at ht
  apply le_of_tendsto_of_tendsto (gridVolume_limit G) ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have H : ((grid G K).card : ℝ) ≤ ((bad K).card : ℝ) * ((K:ℝ)+1) +
      ((grid (dropVertex G u) K).card : ℝ) * ((C K:ℝ)+1) := by
    exact_mod_cast grid_card_dropVertex_cap G u K (C K) (bad K) (hcap K)
  rw [hcard,pow_succ]
  calc
    _ ≤ _ / ((K:ℝ)^Fintype.card W * K) := div_le_div_of_nonneg_right H (by positivity)
    _ = _ := by
      change _ = (↑(bad K).card / (K:ℝ)^Fintype.card W) * (1 + 1/K) +
        (↑(grid (dropVertex G u) K).card / (K:ℝ)^Fintype.card W) * ((↑(C K)+1)/K)
      field_simp

#print axioms gridVolume_dropVertex_cap

#print axioms grid_card_dropVertex_cap
#print axioms gridVolume_dropVertex
end
end KiwiLean.P6b
