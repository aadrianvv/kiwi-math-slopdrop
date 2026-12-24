import KiwiLean.P6c.CoreClean
import KiwiLean.P6c.DegreeDomination
import KiwiLean.P6c.SectorTopup
import KiwiLean.P6c.SortedRelabel

/-! A clean maximizing core realizes the labeled degree optimum. -/
namespace KiwiLean.P6c.Structure
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
  {C : Finset V} {r q K : ℕ}

/-- The clean poset's actual extension fraction equals W of its center
degrees. Transposition reverses the order but preserves its count. -/
theorem Core.clean_fraction (H : Core r q K C) (hclean : ¬coreDefect C)
    (hmax : MaximalAtCount V) :
    (KiwiLean.P6a.extensions V : ℝ) / (Fintype.card V).factorial =
      Local.W (layerDegree (coreIncidence C)) := by
  have hn := nested_transposeLayer (coreIncidence C) (H.clean_nested hclean hmax)
  have he := Local.layer_fraction_eq_W (transposeLayer (coreIncidence C)) hn
  have hd : (fun a ↦ (transposeLayer (coreIncidence C) a).card) =
      layerDegree (coreIncidence C) := funext (transposeLayer_card (coreIncidence C))
  rw [layerExtensionCount_transpose, hd, Fintype.card_congr (coreSplit C)] at he
  rw [H.clean_count hclean]
  exact he

/-- Realize every labeled competitor by initial segments of the same
leaf set size. Both its ground size and its comparison budget are exact. -/
theorem Core.labeled_max (H : Core r q K C) (hclean : ¬coreDefect C)
    (hmax : MaximalAtCount V) :
    Global.LabeledMax (Fintype.card V-r) (comparisonCount V)
      (layerDegree (coreIncidence C)) := by
  let n := Fintype.card V-r
  have hn : Fintype.card ↥(Cᶜ) = n := by
    rw [Fintype.card_coe, card_compl, H.size_eq]
  have hs : Fintype.card ↥C + n = Fintype.card V := by
    have hh := Fintype.card_congr (coreSplit C)
    rw [Fintype.card_sum, hn] at hh
    exact hh
  refine ⟨fun a ↦ (H.degree_bounds a).2.trans_eq hn, core_clean_total C hclean, ?_⟩
  intro u hu hsum
  have hcard : Fintype.card (Fin n ⊕ ↥C) = Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_fin, add_comm, hs]
  have hm := (canonicalNeighbors_exact_comparisons n u hu).trans hsum
  have he := @hmax (Fin n ⊕ ↥C) _ _ (layerOrder (canonicalNeighbors n u)) hcard hm
  change layerExtensionCount (canonicalNeighbors n u) ≤ KiwiLean.P6a.extensions V at he
  have hu' := canonical_fraction_eq_W u (N := n) hu
  rw [hs] at hu'
  rw [← hu', ← H.clean_fraction hclean hmax]
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)

#print axioms Core.clean_fraction
#print axioms Core.labeled_max
end
end KiwiLean.P6c.Structure
