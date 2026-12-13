module

public import KiwiLean.P16a.ForestGrowthStep

/-! Growth from several initial vertices, with control of the cost of
obtaining a prescribed excess of edges over vertices. -/

@[expose] public section
namespace KiwiLean.P16a.Bicycle
open Finset

variable {E V : Type} [DecidableEq E] [DecidableEq V] {a b : E → V}
    {H P₀ P : Finset E} {S₀ S : Finset V} {ρ : ℝ} {s k : ℕ}

/-- Only the initial vertex deficit plus the desired excess needs to be
paid for with extra edges. Each such edge requires at most two paths. -/
theorem Forest.extra (tr : Forest a b H P₀ S₀ k S P) (hc : S₀.card ≤ P₀.card+s)
    {B : Finset E} (hb : B ⊆ H) (hv : vertices a b B ⊆ S) (he : S.card+s ≤ B.card) :
    ∃ U ⊆ H, (vertices a b U).card + s ≤ U.card ∧ U.card ≤ P₀.card+(4*k+2)*s := by
  have hmore : S₀.card+s-P₀.card ≤ (B \ P).card := by
    have h1 := card_sdiff_add_card_inter B P
    have h2 : (B ∩ P).card ≤ P.card := card_le_card inter_subset_right
    have h3 := tr.count
    omega
  obtain ⟨R,hr,hrc⟩ := exists_subset_card_eq hmore
  have hbr : R ⊆ B := hr.trans sdiff_subset
  have hc' : (vertices a b R).card ≤ 4*s := by
    have ha : (R.image a).card ≤ R.card := card_image_le
    have hb : (R.image b).card ≤ R.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨Q,hq,_,hqc,hqv⟩ := tr.paths _ ((vertices_mono a b hbr).trans hv)
  have hd : Disjoint Q R :=
    disjoint_left.mpr fun _ he he' => (mem_sdiff.mp (hr he')).2 (hq he)
  refine ⟨Q ∪ R, union_subset (hq.trans tr.edges) (hbr.trans hb), ?_⟩
  rw [vertices_union, card_union_of_disjoint hd]
  have hk := Nat.mul_le_mul_left k hc'
  rw [show (4*k+2)*s = k*(4*s)+2*s by ring]
  omega

private theorem forest_growth_aux (hH : H.Nonempty) (hρ : 0 ≤ ρ)
    (hd : ∀ S ⊆ vertices a b H, (1+ρ)*S.card ≤ (incident a b H S).card)
    (hp : P₀ ⊆ H) (hv : vertices a b P₀ ⊆ S₀) (hs : S₀ ⊆ vertices a b H)
    (hc : S₀.card ≤ P₀.card+s) (hsize : 2*(s:ℝ) ≤ ρ*S₀.card) (k : ℕ) :
    (∃ U ⊆ H, (vertices a b U).card + s ≤ U.card ∧ U.card ≤ P₀.card+(4*k+2)*s) ∨
    ∃ S ⊆ vertices a b H, ∃ P, Forest a b H P₀ S₀ k S P ∧
      (1+ρ/2)^k * S₀.card ≤ (S.card:ℝ) := by
  induction k with
  | zero => exact Or.inr ⟨S₀,hs,P₀,Forest.start hp hv,by simp⟩
  | succ k ih =>
    rcases ih with ⟨U,hu,hv',hc'⟩ | ⟨S,hs',P,tr,hb⟩
    · exact Or.inl ⟨U,hu,hv',hc'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩
    obtain ⟨P',tr'⟩ := tr.step hH
    let B := incident a b H S
    let S' := S ∪ vertices a b B
    have hB : B ⊆ H := filter_subset _ _
    rcases le_or_gt (S'.card+s) B.card with he | he
    · exact Or.inl (tr'.extra hc hB subset_union_right he)
    · refine Or.inr ⟨S',union_subset hs' (vertices_mono a b hB),P',tr',?_⟩
      rw [pow_succ', mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+ρ/2))
      have hf : (B.card:ℝ) ≤ S'.card+(s:ℝ) := by exact_mod_cast he.le
      have hh := hsize.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card tr.roots)) hρ)
      have hd' : (1+ρ)*S.card ≤ (B.card:ℝ) := hd S hs'
      linarith only [hf,hh,hd']

/-- If the initial set is large enough, the expansion covers an additive
loss of s edges per step while preserving geometric growth. -/
theorem forest_growth (hH : H.Nonempty) (hρ : 0 ≤ ρ)
    (hd : ∀ S ⊆ vertices a b H, (1+ρ)*S.card ≤ (incident a b H S).card)
    (hp : P₀ ⊆ H) (hv : vertices a b P₀ ⊆ S₀) (hs : S₀ ⊆ vertices a b H)
    (hc : S₀.card ≤ P₀.card+s) (hsize : 2*(s:ℝ) ≤ ρ*S₀.card) (k : ℕ) :
    (∃ U ⊆ H, (vertices a b U).card + s ≤ U.card ∧ U.card ≤ P₀.card+(4*k+2)*s) ∨
    ∃ S ⊆ vertices a b H, (1+ρ/2)^k * S₀.card ≤ (S.card:ℝ) := by
  rcases forest_growth_aux hH hρ hd hp hv hs hc hsize k with h | ⟨S,hS,P,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨S,hS,h⟩

/-- An expansion bound exceeding the total number of vertices forces a
small subfamily of excess at least s. -/
theorem forest_excess_of_pow (hH : H.Nonempty) (hρ : 0 ≤ ρ)
    (hd : ∀ S ⊆ vertices a b H, (1+ρ)*S.card ≤ (incident a b H S).card)
    (hp : P₀ ⊆ H) (hv : vertices a b P₀ ⊆ S₀) (hs : S₀ ⊆ vertices a b H)
    (hc : S₀.card ≤ P₀.card+s) (hsize : 2*(s:ℝ) ≤ ρ*S₀.card)
    (hpow : ((vertices a b H).card:ℝ) < (1+ρ/2)^k*S₀.card) :
    ∃ U ⊆ H, (vertices a b U).card + s ≤ U.card ∧ U.card ≤ P₀.card+(4*k+2)*s := by
  rcases forest_growth hH hρ hd hp hv hs hc hsize k with h | ⟨S,hS,h⟩
  · exact h
  · exact (hpow.not_ge (h.trans (Nat.cast_le.mpr (card_le_card hS)))).elim

end KiwiLean.P16a.Bicycle
