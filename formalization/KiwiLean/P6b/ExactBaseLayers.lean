import KiwiLean.P6b.ExactPosetShape
import KiwiLean.P6b.CompleteVolume

/-! No internal and no missing edges force complete antichain layers
in an actual linear order of the colors. The value is the whole
factorial product, not just an upper bound. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [PartialOrder V]

def Layers (c : V → I) : Prop :=
  ∃ r : I → ℕ, Function.Injective r ∧ ∀ x y, x < y ↔ r (c x) < r (c y)

omit [Fintype V] in
private theorem repeated_layer {c : V → I}
    (h : ∀ x y, (compGraph V).Adj x y ↔ c x ≠ c y)
    {x y z w : V} (hxy : x < y) (hx : c x = c z) (hy : c y = c w) : z < w := by
  have hn := (h x y).mp (.inl hxy)
  have hz : z < y := by
    rcases (h z y).mpr (by simpa only [← hx] using hn) with h' | h'
    · exact h'
    exact False.elim ((h x z).mp (.inl (hxy.trans h')) hx)
  rcases (h z w).mpr (by rwa [← hx,← hy]) with h' | h'
  · exact h'
  exact False.elim ((h w y).mp (.inl (h'.trans hz)) hy.symm)

theorem clean_layers (c : V → I)
    (hs : ∀ i, 0 < sizes c i)
    (h : ∀ x y, (compGraph V).Adj x y ↔ c x ≠ c y) : Layers c := by
  have hs' (i) : ∃ v, c v = i := by
    obtain ⟨v,hv⟩ := card_pos.mp (hs i)
    exact ⟨v,(mem_filter.mp hv).2⟩
  choose v hv using hs'
  let r (i : I) := (univ.filter (fun y ↦ y < v i)).card
  have hlt (i j) (hij : v i < v j) : r i < r j := by
    apply card_lt_card
    refine ⟨fun _ hy ↦ mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hy).2).trans hij⟩,?_⟩
    intro he
    exact (lt_irrefl (v i)) ((mem_filter.mp (he (mem_filter.mpr ⟨mem_univ _,hij⟩))).2)
  have hc (i j) (hne : i ≠ j) : (compGraph V).Adj (v i) (v j) :=
    (h _ _).mpr (by rwa [hv,hv])
  refine ⟨r,?_,?_⟩
  · intro i j he
    by_contra hne
    rcases hc i j hne with h'|h'
    · exact (hlt i j h').ne he
    · exact (hlt j i h').ne he.symm
  · intro x y
    constructor
    · intro hxy
      exact hlt _ _ (repeated_layer h hxy (hv _).symm (hv _).symm)
    · intro hxy
      have hn : c x ≠ c y := fun he ↦ hxy.ne (congrArg r he)
      rcases hc _ _ hn with ha | ha
      · exact repeated_layer h ha (hv _) (hv _)
      · exact (hxy.not_ge (hlt _ _ ha).le).elim

theorem base_maximum [DecidableEq V] [Fintype I] [LinearOrder I] [Nonempty I]
    (c : V → I) (hs : ∀ i, 0 < sizes c i)
    (hi : internalCount (compGraph V) c = 0) (hd : missingCount (compGraph V) c = 0) :
    Layers c ∧ extensions V = ∏ i, (sizes c i).factorial := by
  have he (x y) : (compGraph V).Adj x y ↔ c x ≠ c y :=
    ⟨(internal_zero _ _).mp hi x y,(missing_zero _ _).mp hd x y⟩
  refine ⟨clean_layers c hs he,?_⟩
  have hv := Chamber.complete_volume (compGraph V) c hs he
  rw [volume_extensions] at hv
  have hh := (div_left_inj' (by positivity : ((Fintype.card V).factorial:ℝ) ≠ 0)).mp hv
  unfold sizes
  exact_mod_cast hh

#print axioms clean_layers
#print axioms base_maximum
end
end KiwiLean.P6b.Exact
