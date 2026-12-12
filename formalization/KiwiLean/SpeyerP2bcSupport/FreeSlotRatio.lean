module

public import KiwiLean.SpeyerP2bcSupport.FreePivot

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure
open scoped BigOperators Classical
variable {n : ℕ}

theorem insertFreeOrder_labels (s : FinOrder n) (p : Fin (n+1)) (z : Fin (n+1) → ℝ) :
    z ∘ insertFreeOrder s p =
      @Fin.insertNth n (fun _ => ℝ) p (z (Fin.last n)) (fun k => z (s k).castSucc) := by
  funext k
  induction k using Fin.succAboveCases p
  · rw [Function.comp_apply,insertFreeOrder_at,Fin.insertNth_apply_same]
  · rw [Function.comp_apply,insertFreeOrder_skip,Fin.insertNth_apply_succAbove]

theorem insertion_free_order_denominator (s : FinOrder n) (p : Fin (n+1)) (hn : 0<n)
    (z : Fin (n+1) → ℝ) (hz : Function.Injective z) :
    (adjacentDenom (List.ofFn fun i => z (s i).castSucc)) /
      (adjacentDenom (List.ofFn (z ∘ insertFreeOrder s p))) =
      insertionWeight n (fun i => 1/(z (Fin.last n) -
        (List.ofFn fun i => z (s i).castSucc).getD (i-1) 0)) p.val := by
  let L : List ℝ := List.ofFn fun i => z (s i).castSucc
  have H : L.length=n := List.length_ofFn
  have hL : L.Nodup := List.nodup_ofFn.mpr (hz.comp ((Fin.castSucc_injective _).comp s.injective))
  have hZ : z (Fin.last n) ∉ L := by
    intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    exact Fin.castSucc_ne_last _ (hz hi)
  have he := actual_denominator_ratio L (by rwa [H]) hL _ hZ p.val (by rw [H]; have := p.isLt; omega)
  rw [H] at he
  rw [insertFreeOrder_labels,ofFn_insertNth]
  exact he

#print axioms insertion_free_order_denominator
end KiwiLean.Speyer.Structure.Cells
