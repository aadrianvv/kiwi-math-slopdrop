import KiwiLean.P6a.Density
import KiwiLean.P6b.ExactDefects
import KiwiLean.P6b.ExactChainCount

/-! Recover the ordered chains and the true cross-comparison budget
from a partition of the incomparability graph with no internal edges. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V]

def chainSizes (c : V → I) (a : I) := (colorPart c a).card

variable [PartialOrder V]

private theorem increasing_color (c : V → I) (hi : internalCount (compGraph V)ᶜ c = 0)
    (a : I) :
    ∃ f : Fin (chainSizes c a) ≃ {x // c x = a}, StrictMono (fun j ↦ (f j).val) := by
  let Y := {x // c x = a}
  have ht (x y : Y) : x ≤ y ∨ y ≤ x := by
    have hh : ¬(compGraph V)ᶜ.Adj x.val y.val := fun h ↦
      (internal_zero _ _).mp hi _ _ h (x.property.trans y.property.symm)
    rw [SimpleGraph.compl_adj] at hh
    by_cases h : x.val = y.val
    · exact Or.inl (le_of_eq (Subtype.ext h))
    have hc : (compGraph V).Adj x.val y.val := of_not_not fun h' ↦ hh ⟨h,h'⟩
    rcases hc with h₀|h₀
    · exact Or.inl h₀.le
    · exact Or.inr h₀.le
  let _ : LinearOrder Y :=
    { (inferInstance : PartialOrder Y) with
      le_total := ht
      toDecidableLE := Classical.decRel _ }
  have hc : Fintype.card Y = chainSizes c a := Fintype.card_subtype (fun v ↦ c v = a)
  exact ⟨(monoEquivOfFin Y hc).toEquiv,(monoEquivOfFin Y hc).strictMono⟩

theorem partition_chains (c : V → I) (hi : internalCount (compGraph V)ᶜ c = 0) :
    ∃ e : Blocks (chainSizes c) ≃ V, ChainBoxes e ∧ ∀ z, c (e z) = z.1 := by
  choose f hf using increasing_color c hi
  exact ⟨(Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv c),
    fun a ↦ hf a,fun z ↦ (f z.1 z.2).property⟩

variable [Fintype I] [DecidableEq I]

theorem partition_budget [Nonempty V] (c : V → I) (hi : internalCount (compGraph V)ᶜ c = 0)
    (e : Blocks (chainSizes c) ≃ V) (hc : ChainBoxes e) :
    (crossPairs e).card = missingCount (compGraph V)ᶜ c := by
  have he := defect_density (compGraph V)ᶜ c
  have h₀ : (Fintype.card V:ℝ)^2 * density (compGraph V)ᶜ =
      (Fintype.card V:ℝ) + 2*(comparisons V:ℝ) := by
    rw [compl_density,mul_add]
    congr 1 <;> field_simp
  rw [h₀,hi,Nat.cast_zero,mul_zero,add_zero] at he
  have hb : Fintype.card V + 2*comparisons V =
      (∑ a, (chainSizes c a)^2) + 2*missingCount (compGraph V)ᶜ c := by
    unfold chainSizes
    exact_mod_cast he
  have hh := chain_count e hc
  omega

theorem least_pair_exists (m : I → ℕ) (hI : 2 ≤ Fintype.card I) :
    ∃ a b, a ≠ b ∧ m b ≤ m a ∧ LeastPair m (m a) (m b) := by
  have hu : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨b,hb,hb'⟩ := exists_min_image univ m hu
  have he : (univ.erase b).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hb,card_univ]
    omega
  obtain ⟨a,ha,ha'⟩ := exists_min_image _ m he
  refine ⟨a,b,(mem_erase.mp ha).1,hb' a (mem_univ _),?_⟩
  intro x y hxy
  refine ⟨le_min (hb' x (mem_univ _)) (hb' y (mem_univ _)),?_⟩
  by_cases hx : x = b
  · have hy : y ≠ b := fun hy ↦ hxy (hx.trans hy.symm)
    exact (ha' y (mem_erase.mpr ⟨hy,mem_univ _⟩)).trans (le_max_right _ _)
  · exact (ha' x (mem_erase.mpr ⟨hx,mem_univ _⟩)).trans (le_max_left _ _)

#print axioms partition_chains
#print axioms partition_budget
#print axioms least_pair_exists
end
end KiwiLean.P6b.Exact
