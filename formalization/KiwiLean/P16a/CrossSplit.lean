module

public import KiwiLean.P16a.Split
public import KiwiLean.P16a.BicycleMany

/-! Separate small labels, ordinary edges, and the graph in which
every bicycle has a terminal edge. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle
open scoped Nat.Prime

/-- Deleting an edge of a minimal ordinary bicycle decreases the maximum
ordinary excess by at least one. Indeed, any ordinary family left after
the deletion gains one unit by adjoining this bicycle. -/
theorem prune_ordinary {ι V : Type} [DecidableEq ι] [DecidableEq V]
    (a b : ι → V) (E : Finset ι) {s : ℕ}
    (h : ∀ T ⊆ E, (∀ x ∈ T, a x ≠ b x) → T.card ≤ (vertices a b T).card + s) :
    ∃ B ⊆ E, E.card ≤ B.card + s ∧
      ∀ T ⊆ B, (∀ x ∈ T, a x ≠ b x) → T.card ≤ (vertices a b T).card := by
  induction s generalizing E with
  | zero => exact ⟨E,Subset.rfl,le_rfl,h⟩
  | succ s ih =>
    by_cases h₀ : ∀ T ⊆ E, (∀ x ∈ T, a x ≠ b x) → T.card ≤ (vertices a b T).card
    · exact ⟨E,Subset.rfl,Nat.le_add_right _ _,h₀⟩
    push Not at h₀
    obtain ⟨T,ht,ho,hpos⟩ := h₀
    obtain ⟨B,hb,hmin⟩ := minimal_bicycle a b hpos
    obtain ⟨e,he⟩ := card_pos.mp (Nat.zero_lt_of_lt hmin.excess)
    have h' (Q) (hq : Q ⊆ E.erase e) (hord : ∀ x ∈ Q, a x ≠ b x) :
        Q.card ≤ (vertices a b Q).card + s := by
      have hgain := hmin.gain (T := Q) he (fun he' => notMem_erase _ _ (hq he'))
      have hu := h (B ∪ Q) (union_subset (hb.trans ht) (hq.trans (erase_subset _ _)))
        (fun x hx => (mem_union.mp hx).elim (fun h => ho x (hb h)) (hord x))
      omega
    obtain ⟨F,hF,hc,hgood⟩ := ih (E.erase e) h'
    have := card_erase_add_one (ht (hb he))
    exact ⟨F,hF.trans (erase_subset _ _),by omega,hgood⟩

/-- The two graph outcomes share a prime-count bound on the number of
vertices. In the last outcome every positive-excess family uses a loop. -/
theorem cross_split {A : Finset ℕ} {n t s U : ℕ}
    (hA : A ⊆ Icc 1 n) (ha : A.card = π n + t) (ht : 3*s ≤ t)
    (hu : U ≤ n.sqrt) (hn : n ≤ U^3) (hs : 0 < s) :
    (∃ E ⊆ A, s ≤ E.card ∧ ∀ x ∈ E, x.primeFactors ⊆ Nat.primesLE U) ∨
    ∃ F ⊆ A, ∃ a b, MiddleGraph F n U a b ∧
      (vertices a b F).card ≤ 2*π n.sqrt + 2*s ∧
      (vertices a b F).card + s ≤ F.card ∧ F.card ≤ 2*π n.sqrt + 4*s ∧
      ((∀ x ∈ F, a x ≠ b x) ∨
        ∀ T ⊆ F, (∀ x ∈ T, a x ≠ b x) → T.card ≤ (vertices a b T).card) := by
  rcases middle_split_prime hA ha ht hu hn hs with h | ⟨E,he,a,b,H,hv,hgain⟩
  · exact Or.inl h
  have hex : ∃ B ⊆ E, (vertices a b B).card + s ≤ B.card ∧
      ((∀ x ∈ B, a x ≠ b x) ∨
        ∀ T ⊆ B, (∀ x ∈ T, a x ≠ b x) → T.card ≤ (vertices a b T).card) := by
    by_cases h : ∀ T ⊆ E, (∀ x ∈ T, a x ≠ b x) → T.card ≤ (vertices a b T).card + s
    · obtain ⟨B,hb,hsize,hpos⟩ := prune_ordinary a b E h
      have := card_le_card (vertices_mono a b hb)
      exact ⟨B,hb,by omega,Or.inr hpos⟩
    push Not at h
    obtain ⟨T,ht,ho,hex⟩ := h
    exact ⟨T,ht,hex.le,Or.inl ho⟩
  obtain ⟨B,hb,hbig,hcase⟩ := hex
  obtain ⟨F,hF,hsize,hbound,_⟩ := (H.restrict hb).reduce_prime hbig
  have hsub := hF.trans hb
  refine Or.inr ⟨F,hsub.trans he,a,b,H.restrict hsub,by omega,hsize.ge,by omega,?_⟩
  exact hcase.imp (fun ho x hx => ho x (hF hx)) (fun h T ht => h T (ht.trans hF))

end KiwiLean.P16a
