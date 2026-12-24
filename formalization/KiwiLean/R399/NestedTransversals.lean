import KiwiLean.R399.TransversalFlip
import KiwiLean.R399.Representatives
import Mathlib.Data.Fintype.EquivFin

/-!
# R399: nested transversals for coarsening partitions

Least representatives for a fixed order form a decreasing sequence.
At a coarser step each external representative was already external at
the finer step. Refining by these external traces therefore preserves
coarsening as well as both extreme partitions.
-/

set_option autoImplicit false
open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V C D : Type*}

theorem refined_coarsens (row : V → V → Prop) {P : V → C} {Q : V → D}
    {S T : Finset V} (hc : ∀ ⦃x y⦄, P x = P y → Q x = Q y) (ht : T ⊆ S)
    {u v : V} (h : refined row P S u = refined row P S v) :
    refined row Q T u = refined row Q T v := by
  have hp := Transversal.old_label h
  have hq := hc hp
  have he : trace row (S.filter fun s => P s ≠ P u) u =
      trace row (S.filter fun s => P s ≠ P u) v := by
    have hh := congrArg Prod.snd h
    change trace row (S.filter fun s => P s ≠ P u) u =
      trace row (S.filter fun s => P s ≠ P v) v at hh
    rwa [← hp] at hh
  apply Prod.ext hq
  change trace row (T.filter fun s => Q s ≠ Q u) u = trace row (T.filter fun s => Q s ≠ Q v) v
  rw [← hq]
  apply (agree_iff_trace row).mp
  intro s hs
  obtain ⟨hst,hne⟩ := mem_filter.mp hs
  exact (agree_iff_trace row).mpr he s (mem_filter.mpr ⟨ht hst,fun h => hne (hc h)⟩)

theorem refined_constant (row : V → V → Prop) {P : V → C} (S : Finset V)
    (h : ∀ x y, P x = P y) (u v : V) :
    refined row P S u = refined row P S v := by
  have he (x : V) : S.filter (fun s => P s ≠ P x) = ∅ := by
    ext s
    simp [h s x]
  simp [refined,he,h u v,trace]

theorem exists_nested_transversals [Fintype V] (row : V → V → Prop)
    (P : ℕ → V → C) (m : ℕ) (hi : Function.Injective (P 0))
    (hf : ∀ x y, P m x = P m y)
    (hc : ∀ i < m, ∀ ⦃x y⦄, P i x = P i y → P (i+1) x = P (i+1) y) :
    ∃ S : ℕ → Finset V,
      (∀ i, (∀ u, ∃ s ∈ S i, P i s = P i u) ∧ Set.InjOn (P i) ↑(S i)) ∧
      (∀ i < m, S (i+1) ⊆ S i) ∧
      Function.Injective (refined row (P 0) (S 0)) ∧
      (∀ x y, refined row (P m) (S m) x = refined row (P m) (S m) y) ∧
      ∀ i < m, ∀ ⦃x y⦄, refined row (P i) (S i) x = refined row (P i) (S i) y →
        refined row (P (i+1)) (S (i+1)) x = refined row (P (i+1)) (S (i+1)) y := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let S := fun i => reps (P i)
  have hn : ∀ i < m, S (i+1) ⊆ S i := fun i h => reps_mono (hc i h)
  refine ⟨S,?_,hn,fun _ _ h => hi (Transversal.old_label h),
    refined_constant row (S m) hf,fun i h _ _ e => refined_coarsens row (hc i h) (hn i h) e⟩
  intro i
  exact ⟨exists_rep (P i),fun x hx y hy h =>
    le_antisymm (mem_reps.mp hx y h.symm) (mem_reps.mp hy x h)⟩

end KiwiLean.R399
