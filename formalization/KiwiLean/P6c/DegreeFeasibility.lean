import Mathlib
import KiwiLean.P6c.TwoLayerCount
import KiwiLean.P6c.StructurePack

/-! Exact feasible nested neighborhoods for every prescribed degree vector,
and bounded top-up of sparse degree sums. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

/-- Fill exactly E missing edges without exceeding the number of available
leaves. Every coordinate changes by at most E. -/
theorem top_up_degrees {A : Type} [Fintype A] [DecidableEq A] (d : A → ℕ)
    (N E : ℕ) (hd : ∀ a, d a ≤ N)
    (hcap : (∑ a, d a)+E ≤ (Fintype.card A)*N) :
    ∃ d' : A → ℕ, (∑ a, d' a) = (∑ a, d a)+E ∧
      ∀ a, d a ≤ d' a ∧ d' a ≤ N ∧ d' a ≤ d a+E := by
  induction E generalizing d with
  | zero => exact ⟨d,by simp,fun a ↦ ⟨le_rfl,hd a,by simp⟩⟩
  | succ E ih =>
    have H : ∃ a, d a < N := by
      by_contra hn
      push Not at hn
      have hh (a : A) : d a = N := le_antisymm (hd a) (hn a)
      have HS : (∑ a, d a) = (Fintype.card A)*N := by simp [hh,Nat.mul_comm]
      omega
    obtain ⟨a,ha⟩ := H
    let d₁ (x : A) := d x + (if x=a then 1 else 0)
    have hsum : (∑ x, d₁ x) = (∑ x, d x)+1 := by
      simp [d₁,Finset.sum_add_distrib]
    have hd₁ (x : A) : d₁ x ≤ N := by
      by_cases hx : x=a
      · subst x
        simpa [d₁] using ha
      · simpa [d₁,hx] using hd x
    obtain ⟨d',hs,hh⟩ := ih d₁ hd₁ (by rw [hsum]; omega)
    refine ⟨d',by rw [hs,hsum]; omega,?_⟩
    intro x
    obtain ⟨h₁,h₂,h₃⟩ := hh x
    have Hx : d x ≤ d₁ x ∧ d₁ x ≤ d x+1 := by
      dsimp [d₁]
      split <;> omega
    exact ⟨Hx.1.trans h₁,h₂,by omega⟩

/-- Choose the first d leaves in a fixed ordering. This does not impose
any restrictions on the degree vector apart from the leaf capacity. -/
def canonicalNeighbors {A : Type} (N : ℕ) (d : A → ℕ) (a : A) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ j.val < d a)

theorem canonicalNeighbors_nested {A : Type} (N : ℕ) (d : A → ℕ) (a b : A) :
    canonicalNeighbors N d a ⊆ canonicalNeighbors N d b ∨
      canonicalNeighbors N d b ⊆ canonicalNeighbors N d a := by
  have H (u v : A) (hle : d u ≤ d v) :
      canonicalNeighbors N d u ⊆ canonicalNeighbors N d v := by
    intro j hj
    simp only [canonicalNeighbors,Finset.mem_filter,Finset.mem_univ,true_and] at *
    exact hj.trans_le hle
  exact (le_total (d a) (d b)).imp (H a b) (H b a)

theorem canonicalNeighbors_card {A : Type} (N : ℕ) (d : A → ℕ) (a : A) (h : d a ≤ N) :
    (canonicalNeighbors N d a).card = d a := by
  let e : Fin (d a) ↪ Fin N := Fin.castLEEmb h
  have H : canonicalNeighbors N d a = Finset.univ.map e := by
    ext j
    rw [canonicalNeighbors,Finset.mem_filter,Finset.mem_map]
    constructor
    · intro hj
      exact ⟨⟨j.val,hj.2⟩,Finset.mem_univ _,rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨Finset.mem_univ _,i.isLt⟩
  rw [H,Finset.card_map,Finset.card_univ,Fintype.card_fin]

#print axioms top_up_degrees
#print axioms canonicalNeighbors_card

/-- The comparison count of a two-layer family is the sum of its
neighborhood degrees, without any nesting assumption. -/
theorem layer_comparisons_eq_sum_degrees {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (N : A → Finset B) :
    @comparisonCount (B ⊕ A) _ (layerOrder N) = ∑ a, (N a).card := by
  classical
  let _ : PartialOrder (B ⊕ A) := layerOrder N
  let E := Structure.edges (Finset.univ : Finset (B ⊕ A))
  have HE : comparisonCount (B ⊕ A) = E.card := Structure.edges_univ.symm
  let f : (Σ a : A, ↥(N a)) → ↥E := fun q ↦
    ⟨(.inl q.2.val,.inr q.1), Structure.mem_edges.mpr
      ⟨mem_univ _,mem_univ _,lt_of_le_of_ne q.2.property Sum.inl_ne_inr⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    have H := congrArg Subtype.val h
    have Ha : a=a' := Sum.inr.inj (congrArg Prod.snd H)
    subst a'
    have Hb : b=b' := Subtype.ext (Sum.inl.inj (congrArg Prod.fst H))
    subst b'
    rfl
  have hs : Function.Surjective f := by
    rintro ⟨⟨b | a,b' | a'⟩,h⟩
    · have hlt := (Structure.mem_edges.mp h).2.2
      have hh := hlt.le
      change b=b' at hh
      subst b'
      exact False.elim (lt_irrefl _ hlt)
    · exact ⟨⟨a',⟨b,(Structure.mem_edges.mp h).2.2.le⟩⟩,rfl⟩
    · have hf : False := (Structure.mem_edges.mp h).2.2.le
      exact hf.elim
    · have hlt := (Structure.mem_edges.mp h).2.2
      have hh := hlt.le
      change a=a' at hh
      subst a'
      exact False.elim (lt_irrefl _ hlt)
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)
  rw [Fintype.card_sigma] at hc
  simp only [Fintype.card_coe] at hc
  exact HE.trans hc.symm

/-- At every degree vector within capacity, the canonical nested family is
a real competitor with exactly the requested total number of comparisons. -/
theorem canonicalNeighbors_exact_comparisons {A : Type} [Fintype A] [DecidableEq A]
    (N : ℕ) (d : A → ℕ) (h : ∀ a, d a ≤ N) :
    @comparisonCount (Fin N ⊕ A) _ (layerOrder (canonicalNeighbors N d)) = ∑ a, d a := by
  rw [layer_comparisons_eq_sum_degrees]
  exact Finset.sum_congr rfl fun a _ ↦ canonicalNeighbors_card N d a (h a)

#print axioms canonicalNeighbors_exact_comparisons
end
end KiwiLean.P6c
