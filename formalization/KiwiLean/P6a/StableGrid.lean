module

public import KiwiLean.P6a.StableGridBasic
public import KiwiLean.P6a.Pyramid
public import KiwiLean.P6a.Stanley

/-! Discrete pyramids for the stable-set polytope, and the interval decomposition
of a chain-polytope grid point into antichains. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Pyramid
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → ℝ}

/-- Embed a coordinate section by giving the deleted vertex zero weight. -/
private lemma stable_extend (i : V) {k : ℕ} {w : {j : V // j ≠ i} → ℕ}
    (hw : w ∈ stableGrid (dropVertex G i) k) :
    StableHull G k (fun j => (extend i w j : ℝ)) := by
  obtain ⟨p,hp,ht,hc,hm⟩ := mem_stableGrid.mp hw
  refine StableHull.of_family univ (fun S => S.image Subtype.val) p (fun S _ => hp S) ht
    (fun S _ hS => ?_) (fun j => ?_)
  · intro j hj l hl hjl
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hl
    have hab := (dropVertex G i).compl_adj a b |>.mp
      (hc S hS ha hb (fun he => hjl (congrArg Subtype.val he)))
    exact (G.compl_adj _ _).mpr ⟨hjl, hab.2⟩
  · by_cases hj : j ≠ i
    · have he (S : Finset {j : V // j ≠ i}) : j ∈ S.image Subtype.val ↔ ⟨j,hj⟩ ∈ S := by
        constructor
        · intro h
          obtain ⟨a,ha,haj⟩ := mem_image.mp h
          exact (Subtype.ext haj : a = ⟨j,hj⟩) ▸ ha
        · exact fun h => mem_image.mpr ⟨⟨j,hj⟩,h,rfl⟩
      change (Pyramid.extend i w j : ℝ) ≤ ∑ t : Finset {j : V // j ≠ i},
        if j ∈ t.image Subtype.val then p t else 0
      rw [Pyramid.extend, dite_eq_left hj]
      refine (hm ⟨j,hj⟩).trans_eq (sum_congr rfl fun S _ => ?_)
      exact if_congr (he S).symm rfl rfl
    · simp only [extend, hj, ↓reduceDIte, Nat.cast_zero]
      exact sum_nonneg fun S _ => ite_nonneg (hp S) le_rfl

/-- Rounding uses one singleton per vertex other than `i`. The saving of
one unit at `i` pays for the fractional part of the pyramid parameter. -/
private lemma stable_point_mem (hx : ∀ i, 0 < x i) (hs : StableHull G 1 x) (k L : ℕ)
    (i : V) (t : ℕ) (w : {j : V // j ≠ i} → ℕ)
    (ht : t ∈ range (⌊(k:ℝ) * x i⌋₊+1))
    (hw : w ∈ stableGrid (dropVertex G i) (k - ⌊(t:ℝ)/x i⌋₊ + L)) :
    point x i t w ∈ stableGrid G (k + L + Fintype.card V) := by
  have ht' : ⌊(t:ℝ)/x i⌋₊ ≤ k := by
    refine Nat.floor_le_of_le ((div_le_iff₀ (hx i)).mpr ?_)
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp ht))).trans
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hx i).le))
  have hr := div_nonneg (Nat.cast_nonneg (α := ℝ) t) (hx i).le
  have h := ((stable_extend i hw).add (hs.smul hr)).add
    (StableHull.indicator G (univ.erase i))
  refine mem_stableGrid.mpr (h.mono ?_ (fun j => ?_))
  · have hc : (((univ.erase i).card : ℝ) + 1) = Fintype.card V := by
      exact_mod_cast (card_erase_add_one (mem_univ i)).trans card_univ
    rw [Nat.cast_add, Nat.cast_sub ht', Nat.cast_add, Nat.cast_add]
    linarith only [hc, Nat.lt_floor_add_one ((t:ℝ)/x i)]
  · by_cases hj : j = i
    · subst j
      simp [point, extend, div_mul_cancel₀ _ (hx i).ne']
    · simp only [point, hj, ↓reduceIte, Nat.cast_add, Nat.cast_one, mem_erase,
        ne_eq, not_false_eq_true, mem_univ, and_self]
      exact add_le_add_left (add_le_add_right (Nat.floor_le (mul_nonneg hr (hx j).le)) _) _

/-- Count all layers of the discrete pyramids by encoding the distinguished
vertex, the layer number, and the remaining grid point. -/
theorem stable_pyramid
    (hx : ∀ i, 0 < x i) (hf : StableHull G 1 x) (k L : ℕ) :
    (∑ i, ∑ t ∈ range (⌊(k:ℝ)*x i⌋₊+1),
      (stableGrid (dropVertex G i) (k - ⌊(t:ℝ)/x i⌋₊ + L)).card) ≤
      (stableGrid G (k+L+Fintype.card V)).card := by
  let T : Finset (Input V) := univ.sigma fun i =>
    (range (⌊(k:ℝ)*x i⌋₊+1)).sigma fun t =>
      stableGrid (dropVertex G i) (k - ⌊(t:ℝ)/x i⌋₊ + L)
  suffices T.card ≤ (stableGrid G (k+L+Fintype.card V)).card by
    simpa only [T, card_sigma] using this
  refine card_le_card_of_injOn (encode x) ?_ (injective hx).injOn
  rintro ⟨i,t,w⟩ h
  obtain ⟨ht,hw⟩ := mem_sigma.mp (mem_sigma.mp h).2
  exact stable_point_mem hx hf k L i t w ht hw

open Stanley

/-- Assign vertex `i` the half-open interval of length `z i` ending at its
Stanley height. Comparable vertices receive disjoint intervals. -/
theorem stableGrid_compGraph (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] (k : ℕ) :
    stableGrid (compGraph V) k = grid (compGraph V) k := by
  refine Subset.antisymm (stableGrid_subset_grid _ _) fun z hz => mem_stableGrid.mpr ?_
  let start (i : V) := (below i).sup (height z)
  let A (t : ℕ) := univ.filter (fun i => start i ≤ t ∧ t < height z i)
  have hA (t : ℕ) (i : V) : i ∈ A t ↔ start i ≤ t ∧ t < height z i := by simp [A]
  refine StableHull.of_family (range k) A (fun _ => 1) (by simp) (by simp)
    (fun t _ _ => ?_) (fun i => ?_)
  · intro i hi j hj hij
    obtain ⟨his,hie⟩ := (hA t i).mp hi
    obtain ⟨hjs,hje⟩ := (hA t j).mp hj
    refine ((compGraph V).compl_adj i j).mpr ⟨hij, fun h => ?_⟩
    rcases compGraph_adj.mp h with h | h
    · exact hie.not_ge (le_trans (Finset.le_sup (mem_below.mpr h)) hjs)
    · exact hje.not_ge (le_trans (Finset.le_sup (mem_below.mpr h)) his)
  · have hk := (mem_orders.mp (height_mem hz)).2 i
    have he : (range k).filter (fun t => i ∈ A t) = Ico (start i) (height z i) := by
      ext t
      simp only [mem_filter, mem_range, hA, mem_Ico]
      omega
    rw [sum_boole, he, Nat.card_Ico]
    have hi : height z i = z i + start i := height_eq z i
    rw [hi, Nat.add_sub_cancel]

end
end KiwiLean.P6a
