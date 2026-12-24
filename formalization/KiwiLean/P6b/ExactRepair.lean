import KiwiLean.P6b.ExactEnergy

/-! Place every exceptional vertex into an actual negligible-neighbor
class. The internal degrees are uniformly o(n); the missing cross
degrees are bounded by a prescribed tolerance, including at the moved
vertices. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart KiwiLean.P6b.Fibers Finset Filter
open scoped Topology Classical
noncomputable section

private theorem placed_neighbors {I U V W : Type} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (c : V → I) (e : W ⊕ U ≃ V) (g : U → I) (x : V)
    (hi : ∀ a b, (G.comap (baseMap e)).Adj a b → c (baseMap e a) ≠ c (baseMap e b))
    (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ u, ((neighborsFor G c (returned e u) (g u)).card:ℝ) ≤ r) :
    ((neighborsFor G (placed e c g) x (placed e c g x)).card:ℝ) ≤ r+Fintype.card U := by
  let d := placed e c g
  let R := univ.image (returned e)
  have hc : R.card ≤ Fintype.card U := card_image_le.trans_eq card_univ
  obtain ⟨a|u,rfl⟩ := e.surjective x
  · have hb : neighborsFor G d (baseMap e a) (d (baseMap e a)) ⊆ R := by
      intro y hy
      obtain ⟨b|v,rfl⟩ := e.surjective y
      · obtain ⟨he,hg⟩ := mem_neighborsFor.mp hy
        change d (baseMap e b) = d (baseMap e a) at he
        exact False.elim ((hi a b hg) (by simpa only [d,placed_left] using he.symm))
      · exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
    exact (Nat.cast_le.mpr ((card_le_card hb).trans hc)).trans (le_add_of_nonneg_left hr)
  · have hb : neighborsFor G d (returned e u) (d (returned e u)) ⊆
        neighborsFor G c (returned e u) (g u) ∪ R := by
      intro y hy
      obtain ⟨b|v,rfl⟩ := e.surjective y
      · obtain ⟨he,hg⟩ := mem_neighborsFor.mp hy
        change d (baseMap e b) = d (returned e u) at he
        exact mem_union_left _ (mem_neighborsFor.mpr
          ⟨by
            change c (baseMap e b) = g u
            simpa only [d,placed_left,placed_right] using he,hg⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
    have hh := (card_le_card hb).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))
    exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_add]; exact add_le_add (hs u) le_rfl)

variable {I U : Type} [DecidableEq I] [Fintype U] {t : ℕ} {p ρ σ τ : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

theorem repaired_good (h : Near t H p i₀ ρ σ G c)
    (e : ∀ j, W j ⊕ U ≃ V j) (g : U → I) {z : U → ℝ} (hτ : 0 < τ)
    (hi : ∀ᶠ j in atTop, ∀ x y, ((G j).comap (baseMap (e j))).Adj x y →
      c j (baseMap (e j) x) ≠ c j (baseMap (e j) y))
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      (τ/2)*Fintype.card (V j))
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u)) atTop (𝓝 (z u)))
    (hs : ∀ u, z u - branchMass t p i₀ (g u) < τ/2)
    (hm : ∀ u, Tendsto (fun j ↦ neighborMass (G j) (c j) (returned (e j) u) (g u))
      atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ x, ProbeGood (G j) (placed (e j) (c j) g) τ x := by
  have hx : ∀ᶠ j in atTop, ∀ u,
      ((outsideMiss (G j) (c j) (returned (e j) u) (g u)).card:ℝ) / Fintype.card (V j) < τ/2 := by
    refine eventually_all.mpr fun u ↦ ?_
    have ht := ((hz u).add (hm u)).sub (h.hm (g u))
    rw [add_zero] at ht
    simpa only [outsideMiss_eq] using ht.eventually_lt_const (hs u)
  have hy : ∀ᶠ j in atTop, ∀ u, neighborMass (G j) (c j) (returned (e j) u) (g u) < τ/2 :=
    eventually_all.mpr fun u ↦ (hm u).eventually_lt_const (half_pos hτ)
  filter_upwards [hi,hc,hx,hy,h.hn.eventually (eventually_gt_atTop 0),
    (h.hn.const_div_atTop (Fintype.card U:ℝ)).eventually_lt_const (half_pos hτ)]
    with j h₀ h₁ h₂ h₄ hn h₃
  intro x
  let d := placed (e j) (c j) g
  have ho : ((outsideMiss (G j) (c j) x (d x)).card:ℝ) ≤ (τ/2)*Fintype.card (V j) := by
    obtain ⟨w|u,rfl⟩ := (e j).surjective x
    · change ((outsideMiss _ _ _ (placed _ _ _ (baseMap (e j) w))).card:ℝ) ≤ _
      rw [placed_left]
      exact h₁ w
    · change ((outsideMiss _ _ _ (placed _ _ _ (returned (e j) u))).card:ℝ) ≤ _
      rw [placed_right]
      exact ((div_lt_iff₀ hn).mp (h₂ u)).le
  have hh : ((crossMiss (G j) d x).card:ℝ) ≤
      ((outsideMiss (G j) (c j) x (d x)).card:ℝ) + Fintype.card U := by
    exact_mod_cast (relabel_crossMiss (G j) (c j) d x).trans
      (Nat.add_le_add_left (placed_moves (e j) (c j) g) _)
  constructor
  · linarith only [hh,ho,(div_lt_iff₀ hn).mp h₃]
  · have hb := placed_neighbors (G j) (c j) (e j) g x h₀
      (r := (τ/2)*Fintype.card (V j)) (by positivity)
      (fun u ↦ ((div_lt_iff₀ hn).mp (h₄ u)).le)
    exact (div_le_iff₀ hn).mpr (by linarith only [hb,(div_lt_iff₀ hn).mp h₃])

#print axioms repaired_good
end
end KiwiLean.P6b.Exact
