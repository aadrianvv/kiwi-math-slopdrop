import KiwiLean.P6b.Transversal
import KiwiLean.P6b.LeaderTail

/-! A missing-degree bound on the actual graph yields the hypothesis
for every slot presentation used by the §2 leader trials. -/
namespace KiwiLean.P6b
open Finset
open scoped Classical

theorem missing_of_crossMiss {V I : Type} [Fintype V] {m : I → ℕ}
    (G : SimpleGraph V) (c : V → I) (slot : ∀ i, Fin (m i) → V) (Δ : ℕ)
    (inj : ∀ i, Function.Injective (slot i))
    (hcol : ∀ i x, c (slot i x) = i)
    (hdeg : ∀ i x, (crossMiss G c (slot i x)).card ≤ Δ) :
    Tail.Missing G slot Δ := by
  intro a b hab x
  refine le_trans ?_ (hdeg a x)
  refine Finset.card_le_card_of_injOn (slot b) ?_ (inj b).injOn
  intro y hy
  exact mem_crossMiss.mpr ⟨by rw [hcol,hcol]; exact hab,(mem_filter.mp hy).2⟩

#print axioms missing_of_crossMiss
end KiwiLean.P6b
