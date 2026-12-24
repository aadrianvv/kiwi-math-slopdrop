import KiwiLean.P6b.IncomparabilityStar
import KiwiLean.P6c.JoinBase

/-! The converse to the incomparability star criterion. In a chain
with one extra point, the number of its incomparable neighbors placed
before it determines the entire linear extension. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6c.Join Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [PartialOrder V]

def ChainAway (z : V) := ∀ a b, a ≠ z → b ≠ z → a ≤ b ∨ b ≤ a

variable [DecidableEq V]

private def ahead (z : V) (w : Rk V) :=
  ((compGraph V)ᶜ.neighborFinset z).filter fun a ↦ w.val a < w.val z

private theorem ahead_strict (z : V) (hc : ChainAway z) {w v : Rk V} {a : V}
    (hw : w.val z < w.val a) (hv : v.val a < v.val z) :
    (ahead z w).card < (ahead z v).card := by
  have ha : a ≠ z := fun he ↦ hv.ne (congrArg v.val he)
  have he : (compGraph V)ᶜ.Adj z a := by
    refine ⟨ha.symm,?_⟩
    rintro (h|h)
    · exact lt_asymm hv (v.property h)
    · exact lt_asymm hw (w.property h)
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hn : x ≠ z := fun h ↦ hx'.ne (congrArg w.val h)
    have hxa : x ≤ a := (hc x a hn ha).resolve_right (fun h ↦
      (hx'.trans hw).not_ge (w.property.monotone h))
    exact mem_filter.mpr ⟨hx,(v.property.monotone hxa).trans_lt hv⟩
  · intro hs
    have hmem : a ∈ ahead z v := mem_filter.mpr ⟨((compGraph V)ᶜ.mem_neighborFinset z a).mpr he,hv⟩
    exact lt_asymm hw (mem_filter.mp (hs hmem)).2

theorem pivot_extension_bound {z : V} (hc : ChainAway z) :
    extensions V ≤ (compGraph V)ᶜ.edgeFinset.card+1 := by
  let G := (compGraph V)ᶜ
  have hs (w : Rk V) : (ahead z w).card ≤ G.edgeFinset.card := by
    apply le_trans (card_filter_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact G.degree_le_card_edgeFinset z
  let code (w : Rk V) : Fin (G.edgeFinset.card+1) := ⟨_,Nat.lt_succ_of_le (hs w)⟩
  have hi : Function.Injective code := by
    intro w v he
    have hh : (ahead z w).card = (ahead z v).card := congrArg Fin.val he
    apply rk_ext_of_imp
    intro x y h
    have hn : x ≠ y := fun h' ↦ h.ne (congrArg w.val h')
    have hne : v.val x ≠ v.val y := fun h' ↦ hn (v.val.injective h')
    refine (lt_or_gt_of_ne hne).resolve_right ?_
    intro h'
    by_cases hx : x = z
    · subst x
      exact (ahead_strict z hc h h').ne hh
    by_cases hy : y = z
    · subst y
      exact (ahead_strict z hc h' h).ne hh.symm
    rcases hc x y hx hy with hxy|hyx
    · exact h'.not_ge (v.property.monotone hxy)
    · exact h.not_ge (w.property.monotone hyx)
  have h := Fintype.card_le_of_injective code hi
  rw [card_rk,Fintype.card_fin] at h
  exact h

theorem pivot_extension_iff [Nonempty V] :
    extensions V = (compGraph V)ᶜ.edgeFinset.card+1 ↔ ∃ z : V, ChainAway z := by
  constructor
  · intro he
    by_cases h : ∃ a b, (compGraph V)ᶜ.Adj a b
    · obtain ⟨z,hz,_⟩ := extensions_incomparability_equality h he
      exact ⟨z,hz⟩
    obtain ⟨z⟩ := ‹Nonempty V›
    refine ⟨z,fun a b _ _ ↦ ?_⟩
    by_contra! h'
    exact h ⟨a,b,fun e ↦ h'.1 e.le,fun ha ↦ ha.elim (h'.1 ∘ LT.lt.le) (h'.2 ∘ LT.lt.le)⟩
  · rintro ⟨z,h⟩
    exact le_antisymm (pivot_extension_bound h) extensions_ge_incomparabilities

#print axioms pivot_extension_bound
#print axioms pivot_extension_iff
end
end KiwiLean.P6b.Exact
