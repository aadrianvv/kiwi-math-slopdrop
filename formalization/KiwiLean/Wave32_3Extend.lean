module

public import KiwiLean.Wave32_3Padding
public import Mathlib.Data.Finset.Option
public import Mathlib.Logic.Equiv.Fin.Basic

public section
namespace KiwiLean.Wave32_3
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem sample {γ : Type*} [DecidableEq γ] (A : Finset γ) (x y z : γ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (A ∩ {x,y,z}).card =
      (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) + (if z ∈ A then 1 else 0) := by
  rw [inter_comm]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
    simp [insert_inter_of_mem,insert_inter_of_notMem,singleton_inter_of_mem,
      singleton_inter_of_notMem,hx,hy,hz,hxy,hxz,hyz]

private theorem old_profile (A : Finset (Option α)) (r : Finset α) :
    (A ∩ r.map Function.Embedding.some).card = (A.eraseNone ∩ r).card := by
  rw [← eraseNone_map_some r, ← eraseNone_inter, eraseNone_map_some,
    card_eraseNone_of_notMem]
  simp

theorem extend_option [Fintype α] (hn : 6 ≤ Fintype.card α)
    {L : Finset (Finset α)} (ht : TripleFamily L) (hr : Resolves L) (hne : L.Nonempty) :
    ∃ M : Finset (Finset (Option α)), TripleFamily M ∧ Resolves M ∧ M.Nonempty ∧
      M.card ≤ L.card + 2 := by
  classical
  obtain ⟨r,hrL⟩ := hne
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp (ht r hrL)
  let old := L.image (fun r => r.map Function.Embedding.some)
  let r₁ : Finset (Option α) := {none,some b,some c}
  let r₂ : Finset (Option α) := {none,some a,some c}
  let M := insert r₁ (insert r₂ old)
  have oldmem (l) (hl : l ∈ L) : l.map Function.Embedding.some ∈ M := by
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hl))
  refine ⟨M, ?_, ?_, ⟨_,mem_insert_self ..⟩, ?_⟩
  · intro l hl
    simp only [M,mem_insert,old,mem_image] at hl
    rcases hl with rfl | rfl | ⟨s,hs,rfl⟩
    · simp [r₁,hbc]
    · simp [r₂,hac]
    · simpa using ht s hs
  · intro A B hA hB he
    have e₀ := he _ (oldmem _ hrL)
    have e₁ := he r₁ (mem_insert_self ..)
    have e₂ := he r₂ (mem_insert_of_mem (mem_insert_self ..))
    simp only [map_insert,map_singleton,Function.Embedding.some_apply] at e₀
    rw [sample _ _ _ _ (by simpa) (by simpa) (by simpa),
        sample _ _ _ _ (by simpa) (by simpa) (by simpa)] at e₀
    simp only [r₁,sample _ none (some b) (some c) (by simp) (by simp) (by simpa using hbc)] at e₁
    simp only [r₂,sample _ none (some a) (some c) (by simp) (by simp) (by simpa using hac)] at e₂
    have en : none ∈ A ↔ none ∈ B := by
      clear * - e₀ e₁ e₂
      by_cases ha : none ∈ A <;> by_cases hb : none ∈ B <;> by_cases ca : some c ∈ A <;> by_cases cb : some c ∈ B <;> simp_all <;> omega
    have ec : A.eraseNone.card = B.eraseNone.card := by
      by_cases ha : none ∈ A
      · rw [card_eraseNone_of_mem ha, card_eraseNone_of_mem (en.mp ha), hA,hB]
      · rw [card_eraseNone_of_notMem ha, card_eraseNone_of_notMem (mt en.mpr ha), hA,hB]
    have ep := resolves_small hr hn ec ((card_eraseNone_le A).trans hA.le)
      (fun l hl => by simpa only [old_profile] using he _ (oldmem l hl))
    ext x
    cases x with
    | none => exact en
    | some x => simpa only [← mem_eraseNone] using (show x ∈ A.eraseNone ↔ x ∈ B.eraseNone by rw [ep])
  · exact (card_insert_le ..).trans (by have h := card_insert_le r₂ old; have h' : old.card ≤ L.card := card_image_le; omega)


theorem rename_resolving (e : α ≃ β) {L : Finset (Finset α)}
    (ht : TripleFamily L) (hr : Resolves L) :
    ∃ M : Finset (Finset β), TripleFamily M ∧ Resolves M ∧ M.card ≤ L.card := by
  classical
  refine ⟨L.image (map e.toEmbedding), ?_, ?_, card_image_le⟩
  · intro r h
    obtain ⟨l,_,rfl⟩ := mem_image.mp h
    simpa using ht l ‹_›
  · intro A B hA hB h
    have inv (S : Finset β) : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
      ext
      simp
    have eq := hr (A.map e.symm.toEmbedding) (B.map e.symm.toEmbedding)
      (by simpa using hA) (by simpa using hB) (by
        intro l hl
        have hi (S : Finset β) :
            ((S.map e.symm.toEmbedding) ∩ l).card = (S ∩ l.map e.toEmbedding).card := by
          rw [← inv S, ← map_inter]
          simp [inv]
        rw [hi,hi]
        exact h _ (mem_image_of_mem _ hl))
    rw [← inv A, ← inv B,eq]

theorem extend_one {n : ℕ} (hn : 6 ≤ n) {L : Finset (Finset (Fin n))}
    (ht : TripleFamily L) (hr : Resolves L) :
    ∃ M : Finset (Finset (Fin (n+1))), TripleFamily M ∧ Resolves M ∧ M.card ≤ L.card+2 := by
  classical
  have hcard : 6 ≤ Fintype.card (Fin n) := by simpa using hn
  have hne : L.Nonempty := by
    by_contra! hem
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    have e : ({a} : Finset _) = {b} := resolves_small hr hcard (by simp) (by simp)
      (by simp [hem])
    have hab : a = b := by simpa using e
    have := congrArg Fin.val hab
    contradiction
  obtain ⟨M,htM,hrM,_,hcM⟩ := extend_option hcard ht hr hne
  obtain ⟨N,htN,hrN,hcN⟩ := rename_resolving (finSuccEquiv n).symm htM hrM
  exact ⟨N,htN,hrN,hcN.trans hcM⟩

theorem extend_many {n : ℕ} (hn : 6 ≤ n) {L : Finset (Finset (Fin n))}
    (ht : TripleFamily L) (hr : Resolves L) (r : ℕ) :
    ∃ M : Finset (Finset (Fin (n+r))), TripleFamily M ∧ Resolves M ∧ M.card ≤ L.card+2*r := by
  induction r with
  | zero => exact ⟨L,ht,hr,by simp⟩
  | succ r ih =>
    obtain ⟨M,htM,hrM,hcM⟩ := ih
    obtain ⟨N,htN,hrN,hcN⟩ := extend_one (n := n+r) (by omega) htM hrM
    exact ⟨N,htN,hrN,by omega⟩

#print axioms extend_many
end KiwiLean.Wave32_3
