import KiwiLean.PermutationCompression.Wave42_6Uniform

namespace KiwiLean.Wave42_6
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def inSupport (t : ℕ) (s : Finset α) (e : Fin t ↪ α) : Prop :=
  ∀ i, e i ∈ s

instance (t : ℕ) (s : Finset α) (e : Fin t ↪ α) : Decidable (inSupport t s e) :=
  inferInstanceAs (Decidable (∀ i : Fin t, e i ∈ s))

def supportEmbeddingEquiv (t : ℕ) (s : Finset α) :
    {e : Fin t ↪ α // inSupport t s e} ≃ (Fin t ↪ ↥s) where
  toFun e := ⟨fun i => ⟨e.1 i,e.2 i⟩,fun _ _ h => e.1.injective (congrArg Subtype.val h)⟩
  invFun e := ⟨⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩,fun i => (e i).prop⟩
  left_inv _e := Subtype.ext (Function.Embedding.ext fun _ => rfl)
  right_inv _e := Function.Embedding.ext fun _ => rfl

theorem support_embedding_count (t : ℕ) (s : Finset α) :
    (∑ e : Fin t ↪ α, if inSupport t s e then (1 : ℝ) else 0) = (s.card.descFactorial t : ℝ) := by
  rw [Finset.sum_boole]
  have E := Fintype.card_congr (supportEmbeddingEquiv t s)
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe] at E
  exact_mod_cast (Fintype.card_subtype (inSupport t s)).symm.trans E

def overlap (s : Finset α) (p : Equiv.Perm α) : Finset α :=
  s.filter (fun a => p a ∈ s)

theorem overlap_falling_moment (t : ℕ) (s : Finset α) :
    (∑ p : Equiv.Perm α, ((overlap s p).card.descFactorial t : ℝ)) /
      Fintype.card (Equiv.Perm α) =
    (s.card.descFactorial t : ℝ)^2 / (Fintype.card α).descFactorial t := by
  classical
  simp_rw [← support_embedding_count]
  rw [Finset.sum_comm]
  simp only [Finset.sum_div]
  have H (e : Fin t ↪ α) (p : Equiv.Perm α) :
      inSupport t (overlap s p) e ↔ inSupport t s e ∧ inSupport t s (p • e) := by
    simp only [inSupport,overlap,Finset.mem_filter,Function.Embedding.smul_apply]
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
  simp_rw [H]
  calc
    _ = ∑ e : Fin t ↪ α, if inSupport t s e then
        (∑ p : Equiv.Perm α, if inSupport t s (p • e) then (1 : ℝ) else 0) /
          Fintype.card (Equiv.Perm α) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : inSupport t s e
      · simp only [he,true_and,ite_true,Finset.sum_div]
      · simp [he]
    _ = ∑ e : Fin t ↪ α, (if inSupport t s e then (1 : ℝ) else 0) *
        ((s.card.descFactorial t : ℝ) / (Fintype.card α).descFactorial t) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : inSupport t s e
      · simp only [he,ite_true,one_mul]
        rw [permutation_embedding_average (fun e => if inSupport t s e then (1 : ℝ) else 0) e,
          support_embedding_count,Fintype.card_embedding_eq,Fintype.card_fin]
      · simp [he]
    _ = _ := by
      rw [← Finset.sum_mul,support_embedding_count]
      ring

#print axioms support_embedding_count
#print axioms overlap_falling_moment
end KiwiLean.Wave42_6
