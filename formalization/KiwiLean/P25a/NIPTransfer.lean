import KiwiLean.P25a.CountableIso
import KiwiLean.P25a.SampleBound
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Encoding

/-! R407. The failure of NIP is witnessed inside a countable
elementary substructure. This applies to the expanded language. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 FirstOrder FirstOrder.Language Cardinal
open scoped FirstOrder Cardinal
set_option autoImplicit false

universe u
variable {α M N : Type u} {L : Language}
    [L.Structure M] [L.Structure N]

theorem NIP.of_equiv (e : M ≃[L] N) (h : NIP L N) : NIP L M := by
  intro σ τ _ _ ψ bad
  apply h ψ
  intro n
  obtain ⟨r,hr⟩ := bad n
  refine ⟨fun i => e ∘ r i,fun S => ?_⟩
  obtain ⟨s,hs⟩ := hr S
  refine ⟨e ∘ s,fun i => ?_⟩
  have eq : Sum.elim (e ∘ r i) (e ∘ s) = e ∘ Sum.elim (r i) s := by
    funext j; rcases j with j|j <;> rfl
  rw [eq,StrongHomClass.realize_formula]
  exact hs i

theorem NIP.of_countable [Infinite M] [Countable L.Symbols]
    (h : ∀ S : L.ElementarySubstructure M, Countable S → NIP L S) : NIP L M := by
  classical
  intro σ τ _ _ ψ bad
  choose r hr using bad
  choose s ok using hr
  let Z := Σ n : ℕ, (Fin n × σ) ⊕ (Finset (Fin n) × τ)
  let a (z : Z) := Sum.elim (Function.uncurry (r z.1)) (Function.uncurry (s z.1)) z.2
  have sm : #(Set.range a) ≤ ℵ₀ := mk_le_aleph0_iff.mpr (Set.countable_range a).to_subtype
  have sc : L.card ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  obtain ⟨S,sub,card⟩ := exists_elementarySubstructure_card_eq L (Set.range a)
    (aleph0.{u}) le_rfl (by simpa using sm) (by simpa using sc) (by simp)
  have count : Countable S := mk_le_aleph0_iff.mp (by simpa using card.le)
  apply h S count ψ
  intro n
  let left (i : Fin n) (j : σ) : S := ⟨r n i j,sub ⟨⟨n,.inl (i,j)⟩,rfl⟩⟩
  let right (T : Finset (Fin n)) (j : τ) : S := ⟨s n T j,sub ⟨⟨n,.inr (T,j)⟩,rfl⟩⟩
  refine ⟨left,fun T => ⟨right T,fun i => ?_⟩⟩
  have eq : S.subtype ∘ Sum.elim (left i) (right T) = Sum.elim (r n i) (s n T) := by
    funext j; rcases j with j|j <;> rfl
  rw [← S.subtype.map_formula,eq]
  exact ok n T i

#print axioms NIP.of_countable
end KiwiLean.P25a
