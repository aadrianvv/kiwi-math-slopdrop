import KiwiLean.P25b.LocalMaps

/-! R408 §5. A partial placement splits a collision while preserving
two later rows. We need to compare their joint colour over the
retained marks only for the two possible collision positions. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

variable {α : Type*} {G H : GroupOn α} {S : Set α} {d : α → α} {L P W : Finset α}

structure Pulse (G H : GroupOn α) (S : Set α) (L P : Finset α) (d : α → α) : Prop where
  sub : H ≤ guard G L
  ls : (L : Set α) ⊆ S
  ps : (P : Set α) ⊆ S
  stable : Set.MapsTo d S S
  lift : Lifts H H S d
  advance : Agree H ((P : Set α) ∪ d '' S) id d

namespace Pulse
variable (p : Pulse G H S L P d)
include p

theorem powers (n : ℕ) : Lifts H H S d^[n] := by
  induction n with
  | zero => exact fun _ _ g hg _ => ⟨g,hg,fun _ _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ']
    exact ih.comp p.lift (p.stable.iterate _)

theorem anchored [DecidableEq α] {a i : ℕ} (ai : a < i) :
    Lifts H (guard H (L.image d^[a])) S d^[i] := by
  have fix : Lifts H (guard H (L.image d^[a])) S d^[a] := by
    intro V hv g hg u
    have sub : (↑(V ∪ L) : Set α) ⊆ S := by
      rw [coe_union]
      exact Set.union_subset hv p.ls
    obtain ⟨f,hf,w⟩ := p.powers a _ sub g hg (by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact u h
      rw [(p.sub hg).2 z h]
      exact p.ls h)
    refine ⟨f,⟨hf,?_⟩,fun z hz => w z (mem_union_left _ hz)⟩
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    rw [w b (mem_union_right _ hb),(p.sub hg).2 b hb]
  have e : d^[i] = d^[a] ∘ d^[i-a] := by
    rw [← Function.iterate_add,Nat.add_sub_of_le ai.le]
  rw [e]
  exact (p.powers _).comp fix (p.stable.iterate _)

theorem jump (n : ℕ) : Agree H ((P : Set α) ∪ d '' S) id d^[n] := by
  apply p.advance.iterate
  intro z hz
  refine Or.inr ⟨z,?_,rfl⟩
  rcases hz with h|⟨y,hy,rfl⟩
  · exact p.ps h
  exact p.stable hy

private theorem paste [DecidableEq α] {a i : ℕ} (ai : a < i) (T : Finset α)
    (ts : (T : Set α) ⊆ S) {g : Equiv.Perm α} (hg : g ∈ H)
    (v : Set.MapsTo g (↑T : Set α) S) :
    ∃ f ∈ G, (∀ z ∈ L, f (d^[a] z) = d^[a] z) ∧ (∀ z ∈ L, f (d^[i] z) = d^[i] z) ∧
      ∀ z ∈ T, f (d^[i] z) = d^[i] (g z) := by
  have sub : (↑(T ∪ L) : Set α) ⊆ S := by
    rw [coe_union]
    exact Set.union_subset ts p.ls
  obtain ⟨f,hf,w⟩ := p.anchored ai _ sub g hg (by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact v h
    rw [(p.sub hg).2 z h]
    exact p.ls h)
  refine ⟨f,(p.sub hf.1).1,fun z hz => hf.2 _ (mem_image_of_mem _ hz),?_,
    fun z hz => w z (mem_union_left _ hz)⟩
  intro z hz
  rw [w z (mem_union_right _ hz),(p.sub hg).2 z hz]

/-- Joint colour agreement over the marks P for the two later rows
with offsets measured from i or j suffices to move P from i to j. -/
theorem separate (ws : (W : Set α) ⊆ S) {a i j k l : ℕ}
    (ai : a < i) (ij : i < j) (jk : j < k) (kl : k < l)
    {g : Equiv.Perm α} (hg : g ∈ guard H P)
    (hk : ∀ z ∈ W, g (d^[k-i] z) = d^[k-j] z)
    (hl : ∀ z ∈ W, g (d^[l-i] z) = d^[l-j] z) :
    ∃ f ∈ G, (∀ z ∈ L, f (d^[a] z) = d^[a] z) ∧ (∀ z ∈ L, f (d^[i] z) = d^[i] z) ∧
      (∀ z ∈ P, f (d^[i] z) = d^[j] z) ∧ (∀ z ∈ W, f (d^[k] z) = d^[k] z) ∧
      ∀ z ∈ W, f (d^[l] z) = d^[l] z := by
  classical
  let T (b : ℕ) := P ∪ W.image d^[k-b] ∪ W.image d^[l-b]
  have sub (b : ℕ) (bk : b < k) : (↑(T b) : Set α) ⊆ (P : Set α) ∪ d '' S := by
    have tail (u : ℕ) (bu : b < u) (z : α) (hz : z ∈ W.image d^[u-b]) :
        z ∈ d '' S := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨r,er⟩ := Nat.exists_eq_succ_of_ne_zero (show u-b ≠ 0 by omega)
      exact ⟨_,p.stable.iterate r (ws hy),by rw [er,Function.iterate_succ_apply']⟩
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact (mem_union.mp h).imp_right (tail k bk z)
    exact .inr (tail l (bk.trans kl) z h)
  have ss : ((P : Set α) ∪ d '' S) ⊆ S := Set.union_subset p.ps p.stable.image_subset
  have gt : Set.MapsTo g (↑(T i) : Set α) (↑(T j) : Set α) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · apply mem_union_left
      rcases mem_union.mp h with h|h
      · rw [hg.2 z h]
        exact mem_union_left _ h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rw [hk _ hy]
      exact mem_union_right _ (mem_image_of_mem _ hy)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [hl _ hy]
    exact mem_union_right _ (mem_image_of_mem _ hy)
  obtain ⟨q,hq,w⟩ := p.jump (j-i) _ (sub j jk)
  have eq (z : α) (hz : z ∈ T i) : (q*g) z = d^[j-i] (g z) := w _ (gt hz)
  obtain ⟨f,hf,fa,fi,act⟩ := p.paste ai (T i) ((sub i (ij.trans jk)).trans ss)
    (H.mul_mem hq hg.1) (by
      intro z hz
      rw [eq z hz]
      exact p.stable.iterate _ (ss (sub j jk (gt hz))))
  have move (z : α) (hz : z ∈ T i) : f (d^[i] z) = d^[j] (g z) := by
    rw [act z hz,eq z hz,← Function.iterate_add_apply,Nat.add_sub_of_le ij.le]
  refine ⟨f,hf,fa,fi,?_,?_,?_⟩
  · intro z hz
    rw [move z (mem_union_left _ (mem_union_left _ hz)),hg.2 z hz]
  · intro z hz
    have h := move _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem d^[k-i] hz)))
    rwa [hk _ hz,← Function.iterate_add_apply,← Function.iterate_add_apply,
      Nat.add_sub_of_le (ij.trans jk).le,Nat.add_sub_of_le jk.le] at h
  intro z hz
  have h := move _ (mem_union_right _ (mem_image_of_mem d^[l-i] hz))
  rwa [hl _ hz,← Function.iterate_add_apply,← Function.iterate_add_apply,
    Nat.add_sub_of_le ((ij.trans jk).trans kl).le,Nat.add_sub_of_le (jk.trans kl).le] at h

end Pulse
#print axioms Pulse.separate
end KiwiLean.P25b
