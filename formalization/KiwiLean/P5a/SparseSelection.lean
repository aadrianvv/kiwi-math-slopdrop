module

public import KiwiLean.P5a.DensityCode
public import KiwiLean.P5a.SparseGridGeometry
public import KiwiLean.P5a.SparseCost
public import KiwiLean.P5a.PolicySubset

/-! Use the union of the two sparse trees. Every mark count in either scan
can be predicted using a single list of integer density differences. -/
@[expose] public section
namespace KiwiLean.P5a.SparseGrid
open Finset Real Classical
variable {m : ℕ} {S : Finset (ClockNode m)}

noncomputable def children (S : Finset (ClockNode m)) : Finset (ClockNode (m+1)) :=
  univ.filter (fun p => clockParent p ∈ S)

@[simp] theorem mem_children {q : ClockNode (m+1)} : q ∈ children S ↔ clockParent q ∈ S :=
  by simp [children]

theorem children_nonempty (hS : S.Nonempty) : (children S).Nonempty := by
  obtain ⟨p,hp⟩ := hS
  exact ⟨clockChild p false, by simpa⟩

theorem children_card (S : Finset (ClockNode m)) : (children S).card = 2 * S.card := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Bool)
  have he : children S = (univ ×ˢ S).map e.toEmbedding := by
    ext q
    obtain ⟨⟨b,p⟩, rfl⟩ := e.surjective q
    rw [mem_children,mem_map_equiv]
    change clockParent (clockChild p b) ∈ S ↔ _
    simp
  rw [he,card_map,card_product,card_univ,Fintype.card_bool]

noncomputable def both (S : Finset (ClockNode m)) (i : ℕ) :=
  nodes S i ∪ nodes (children S) i

theorem both_parent {j : ℕ} {p : ClockNode (j+1)} (hp : p ∈ both S (j+1)) :
    clockParent p ∈ both S j := by
  rw [both,mem_union] at hp ⊢
  exact hp.imp parent_mem parent_mem

theorem both_size (hS : S.Nonempty) (j : ℕ) :
    (both S (j+1)).card ≤ 3 * min (2^j) (6*S.card) := by
  have ha := card_nodes hS (j+1)
  have hb := card_nodes (children_nonempty hS) (j+1)
  rw [children_card, pow_succ] at hb
  have hc := (card_le_univ (both S (j+1))).trans_eq (card_clockNode _)
  rw [pow_succ] at hc ha
  have hd : (both S (j+1)).card ≤ _ := card_union_le _ _
  omega

theorem both_count (hS : S.Nonempty) :
    (S.card:ℝ) ≤ ∑ j ∈ range (m+1), ((both S (j+1)).card:ℝ) ∧
    (∑ j ∈ range (m+1), ((both S (j+1)).card:ℝ)) ≤
      36 * S.card * (1 + log ((2:ℝ)^m / S.card)) := by
  constructor
  · have hsub : children S ⊆ both S (m+1) :=
      fun _ h => mem_union.mpr (Or.inr (mem_leaves.mp (selected_leaf h)).1)
    have hc := card_le_card hsub
    rw [children_card] at hc
    exact le_trans (b := ((both S (m+1)).card:ℝ))
      (by exact_mod_cast (show S.card ≤ (both S (m+1)).card by omega))
      (single_le_sum (f := fun i => ((both S (i+1)).card:ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self _)))
  · have h := sum_node_bound (card_pos.mpr hS) ((card_le_univ S).trans_eq (card_clockNode m))
      (fun j => min (2^j) (6*S.card)) (fun _ _ => le_rfl)
    rw [Nat.cast_sum] at h
    have hu := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)
    rw [mul_sum] at hu
    refine le_trans ?_ (hu.trans_eq (by ring))
    exact sum_le_sum fun j _ => by exact_mod_cast both_size hS j

noncomputable def selection (S : Finset (ClockNode m)) : DensityCode.Selection :=
  fun j => both S (j+1)

noncomputable def describe (ρ : ℝ) (D : ClockTree) (S : Finset (ClockNode m)) : List Bool :=
  PolicyCode.pair (PolicyCode.subsetCode (indexEquiv m).toEmbedding S,
    PolicyCode.encodeSigned (DensityCode.record ρ D (selection S) m))

variable {ρ : ℝ} {D D' : ClockTree}

theorem recovered_set {T : Finset (ClockNode m)} (h : describe ρ D S = describe ρ D' T) :
    S = T :=
  PolicyCode.subsetCode_injective _ (congrArg Prod.fst (PolicyCode.pair_injective h))

theorem recovered_density (h : describe ρ D S = describe ρ D' S)
    (hroot : ∀ p, ⌊D 0 p / ρ ^ (2 / 3 : ℝ)⌋ = ⌊D' 0 p / ρ ^ (2 / 3 : ℝ)⌋)
    {j : ℕ} (hj : j ≤ m+1) {p : ClockNode j} (hp : p ∈ both S j) :
    ⌊D j p / ρ ^ (2 / 3 : ℝ)⌋ = ⌊D' j p / ρ ^ (2 / 3 : ℝ)⌋ := by
  cases j with
  | zero => exact hroot p
  | succ j =>
    exact DensityCode.rounded_eq_of_code_eq (S := selection S)
      (congrArg Prod.snd (PolicyCode.pair_injective h)) hroot
      (fun _ _ _ hp => both_parent hp) (Nat.le_of_succ_le_succ hj) hp

open scoped BigOperators

theorem describe_length (hS : S.Nonempty) (hρ : 1 ≤ ρ) (hD : ∀ k p, 0 ≤ D k p)
    (hm : ∀ k, (𝔼 p, D k p) ≤ ρ) :
    let A := codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m
    ((describe ρ D S).length : ℝ) ≤
      (41 + 7 * 48 * (1 + log (1 + 2 * 48))) * S.card *
        (1 + log ((2:ℝ)^m / S.card))^2 * (1 + log A) := by
  intro A
  have hk : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have hk' := zero_lt_one.trans_le hk
  have hu : (S.card:ℝ) ≤ (2:ℝ)^m := by
    exact_mod_cast (card_le_univ S).trans_eq (card_clockNode m)
  have hl := log_nonneg ((one_le_div hk').mpr hu)
  have ha : 0 ≤ log A := log_nonneg
    (DensityCode.factor_ge_one (zero_lt_one.trans_le hρ) hD hm m)
  obtain ⟨hlow,hhigh⟩ := both_count hS
  let p := (S.card:ℝ) / (2:ℝ)^m
  have hp : (2:ℝ)^m * p = S.card := mul_div_cancel₀ _ (by positivity)
  have he : 1 / p = (2:ℝ)^m / S.card := by unfold p; field_simp
  have hd := DensityCode.sparse_length hρ hD hm (selection S) m
    (C := 48) le_rfl (show 0 < p by unfold p; positivity)
    ((div_le_one (by positivity)).mpr hu) (by rw [hp]; exact hlow) (by
      rw [mul_assoc (48:ℝ),hp,he]
      exact hhigh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)))
  rw [mul_assoc _ ((2:ℝ)^m) p, hp, he] at hd
  have hs := PolicyCode.subsetCode_length (indexEquiv m).toEmbedding S
  rw [Nat.cast_pow, Nat.cast_ofNat] at hs
  have hb : 1 ≤ (S.card:ℝ) * (1 + log ((2:ℝ)^m / S.card)) :=
    one_le_mul_of_one_le_of_one_le hk (le_add_of_nonneg_right hl)
  have hb' := le_mul_of_one_le_right (zero_le_one.trans hb)
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hl) (le_add_of_nonneg_right ha))
  apply (PolicyCode.pair_length _).trans
  dsimp only
  unfold A at *
  linarith only [hs,hb,hb',hd]

end KiwiLean.P5a.SparseGrid
