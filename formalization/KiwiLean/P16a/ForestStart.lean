module

public import KiwiLean.P16a.BicycleTree

/-! Initial edge and vertex sets for the forest exploration. -/

@[expose] public section
namespace KiwiLean.P16a.Bicycle
open Finset

variable {E V : Type} [DecidableEq E] [DecidableEq V] (a b : E → V)
    {A H : Finset E} {v u s : ℕ}

/-- Maximizing the number of edges minus the weighted number of vertices
gives expansion while preserving the original lower bound on that difference. -/
theorem forest_dense (hv : (vertices a b A).card ≤ v) (hu : v+u ≤ A.card)
    (hs : 0 < s) (h4 : 4*s ≤ u) :
    ∃ H ⊆ A, (vertices a b H).card + 2*s ≤ H.card ∧
      ∀ S ⊆ vertices a b H, (1+(u:ℝ)/(2*v))*S.card ≤ (incident a b H S).card := by
  have hv₀ : 0 < v := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < A.card by omega)
    exact (card_pos.mpr ⟨a e,(mem_vertices a b).mpr ⟨e,he,Or.inl rfl⟩⟩).trans_le hv
  let ρ := 1 + (u:ℝ)/(2*v)
  have hρ : 1 ≤ ρ := le_add_of_nonneg_right (by positivity)
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  let F (B : Finset E) := (B.card : ℝ) - ρ * (vertices a b B).card
  obtain ⟨H,hH,hmax⟩ := exists_max_image A.powerset F ⟨A,mem_powerset.mpr Subset.rfl⟩
  have hsub := mem_powerset.mp hH
  refine ⟨H,hsub,?_,?_⟩
  · have hA := hmax A (mem_powerset.mpr Subset.rfl)
    have h₁ : ρ * (vertices a b A).card ≤ (v:ℝ) + u/2 := by
      calc
        _ ≤ ρ * v := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) hρ₀
        _ = _ := by unfold ρ; field_simp
    have h₂ : (vertices a b H).card ≤ ρ * (vertices a b H).card :=
      le_mul_of_one_le_left (by positivity) hρ
    unfold F at hA
    have h₃ : (v:ℝ) + u ≤ A.card := by exact_mod_cast hu
    have h₄ : 4*(s:ℝ) ≤ u := by exact_mod_cast h4
    exact_mod_cast (show ((vertices a b H).card:ℝ) + 2*s ≤ H.card by
      linarith only [hA,h₁,h₂,h₃,h₄])
  intro S hS
  let B := H \ incident a b H S
  have hb : B ⊆ H := sdiff_subset
  have hB := hmax B (mem_powerset.mpr (hb.trans hsub))
  have hvs : vertices a b B ⊆ vertices a b H \ S := by
    intro x hx
    refine mem_sdiff.mpr ⟨vertices_mono a b hb hx, ?_⟩
    obtain ⟨e,he,h⟩ := (mem_vertices a b).mp hx
    intro h'
    exact (mem_sdiff.mp he).2 (mem_filter.mpr
      ⟨hb he,by rcases h with rfl|rfl; exact Or.inl h'; exact Or.inr h'⟩)
  have hc : ((vertices a b B).card : ℝ) + S.card ≤ (vertices a b H).card := by
    exact_mod_cast (Nat.add_le_add_right (card_le_card hvs) S.card).trans_eq
      (card_sdiff_add_card_eq_card hS)
  have hb' : (B.card : ℝ) + (incident a b H S).card = H.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show incident a b H S ⊆ H from filter_subset _ _)
  unfold F at hB
  change ρ * S.card ≤ (incident a b H S).card
  linarith only [hB,hb',mul_le_mul_of_nonneg_left hc hρ₀]

/-- Whenever the current edge set has one more vertex than edge, expansion
supplies a new incident edge. Otherwise even a fresh component is affordable. -/
private theorem forest_prefix
    (hd : ∀ S ⊆ vertices a b H, S.card ≤ (incident a b H S).card)
    (k : ℕ) (hk : k ≤ H.card) :
    ∃ B ⊆ H, B.card = k ∧ (vertices a b B).card ≤ k+1 := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [vertices]⟩
  | succ k ih =>
    obtain ⟨B,hB,hk',hv⟩ := ih (by omega)
    have hins (e : E) : vertices a b (insert e B) =
        insert (a e) (insert (b e) (vertices a b B)) := by
      simp only [vertices,image_insert,insert_union,union_insert]
      exact Finset.insert_comm ..
    by_cases h : (vertices a b B).card ≤ k
    · obtain ⟨e,he,hne⟩ := exists_mem_notMem_of_card_lt_card
        (show B.card < H.card by omega)
      refine ⟨insert e B,insert_subset he hB,by rw [card_insert_of_notMem hne,hk'],?_⟩
      rw [hins]
      exact (card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ h)))
    have hc := hd _ (vertices_mono a b hB)
    obtain ⟨e,he,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show B.card < (incident a b H (vertices a b B)).card by omega)
    obtain ⟨he,hmeet⟩ := mem_filter.mp he
    refine ⟨insert e B,insert_subset he hB,by rw [card_insert_of_notMem hne,hk'],?_⟩
    rw [hins]
    rcases hmeet with h₁|h₂
    · rw [insert_eq_of_mem (mem_insert_of_mem h₁)]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hv)
    · rw [insert_eq_of_mem h₂]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hv)

/-- A bounded number of starting labels either gives the desired excess
immediately or supplies enough roots for the subsequent forest growth. -/
theorem forest_start (hv : (vertices a b A).card ≤ v) (hu : v+u ≤ A.card)
    (hs : 0 < s) (h4 : 4*s ≤ u) :
    ∃ H ⊆ A, (∀ S ⊆ vertices a b H,
        (1+(u:ℝ)/(2*v))*S.card ≤ (incident a b H S).card) ∧
      ∃ B ⊆ H, B.card ≤ ⌈4*(s:ℝ)*v/u⌉₊+2*s ∧ (vertices a b B).card ≤ B.card + 1 ∧
        ((vertices a b B).card + s ≤ B.card ∨ 4*(s:ℝ)*v/u ≤ (vertices a b B).card) := by
  obtain ⟨H,hH,hc,hd⟩ := forest_dense a b hv hu hs h4
  refine ⟨H,hH,hd,?_⟩
  let k := ⌈4*(s:ℝ)*v/u⌉₊+2*s
  rcases le_total H.card k with hk | hk
  · exact ⟨H,Subset.rfl,hk,by omega,Or.inl (by omega)⟩
  have hd' (S) (hS : S ⊆ vertices a b H) : S.card ≤ (incident a b H S).card := by
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) S.card)
      (show 1 ≤ 1 + (u:ℝ)/(2*v) from le_add_of_nonneg_right (by positivity))).trans (hd S hS)
  obtain ⟨B,hB,hk',hv'⟩ := forest_prefix a b hd' k hk
  refine ⟨B,hB,hk'.le,by omega,?_⟩
  by_cases h : (vertices a b B).card + s ≤ B.card
  · exact Or.inl h
  exact Or.inr (Nat.ceil_le.mp (by unfold k at hk'; omega))

end KiwiLean.P16a.Bicycle
