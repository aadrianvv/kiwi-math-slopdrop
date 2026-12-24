import KiwiLean.R552.ExposureCounts

/-!
# Unexposed choices are exact matchings of the residual graph

The extra exposed edges are those incident with any designated bad
vertex. Vacant bad vertices are deleted even if no exposed edge meets
them; hence the residual graph records only unexposed choices.
-/

set_option autoImplicit false
noncomputable section
open Finset SimpleGraph
namespace KiwiLean.R552.Profile

open Sparse
variable {V : Type*} [DecidableEq V] [Fintype V] (G H : SimpleGraph V) (A : Finset V)

def touches (A : Finset V) : Finset (Sym2 V) :=
  univ.filter fun e => ∃ v ∈ A, v ∈ e

@[simp] lemma mem_touches {e : Sym2 V} :
    e ∈ touches A ↔ ∃ v ∈ A, v ∈ e := by simp [touches]

def visible := additions G H ∪ touches A

def remaining (A : Finset V) (F : Finset (Sym2 V)) := free F \ A

lemma invisible {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∉ visible G H A ↔ e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∉ A := by
  simp only [visible,mem_union,mem_additions,he,true_and,mem_touches,not_or,not_not,not_exists]
  exact and_congr_right fun _ => ⟨fun h v hv ha => h v ⟨ha,hv⟩,
    fun h v hv => h v hv.2 hv.1⟩

private abbrev Inside (F : Finset (Sym2 V)) (k : ℕ) :=
  {M : SizedMatching (G ⊓ H) k // ∀ e ∈ M.1, ∀ v ∈ e, v ∈ remaining A F}

private abbrev Outside (F : Finset (Sym2 V)) (k : ℕ) :=
  {J : SizedMatching G k // visible G H A ∩ J.1 = F}

variable {G H A} {F : Finset (Sym2 V)} {k : ℕ}

private lemma outside_sub (J : Outside G H A F k) : F ⊆ J.1.1 :=
  (subset_of_eq J.2.symm).trans inter_subset_right

private def trim (J : Outside G H A F k) : Inside G H A F (k-F.card) := by
  have inv (e : Sym2 V) (he : e ∈ J.1.1 \ F) : e ∉ visible G H A := fun h =>
    (mem_sdiff.mp he).2 (J.2 ▸ mem_inter.mpr ⟨h,(mem_sdiff.mp he).1⟩)
  have he (e : Sym2 V) (he : e ∈ J.1.1 \ F) :=
    (invisible G H A (J.1.2.1.1 e (mem_sdiff.mp he).1)).mp (inv e he)
  refine ⟨⟨J.1.1 \ F,⟨?_,(J.1.2.1.mono sdiff_subset).2⟩,?_⟩,?_⟩
  · intro e h
    rw [edgeSet_inf]
    exact ⟨J.1.2.1.1 _ (mem_sdiff.mp h).1,(he e h).1⟩
  · rw [card_sdiff_of_subset (outside_sub J),J.1.2.2]
  · intro e h v hv
    refine mem_sdiff.mpr ⟨mem_free.mpr ?_,(he e h).2 v hv⟩
    intro f hf hvf
    exact (mem_sdiff.mp h).2
      ((J.1.2.1.eq_of_incident (mem_sdiff.mp h).1 (outside_sub J hf) hv hvf).symm ▸ hf)

private lemma inside_clean (M : Inside G H A F k) {e : Sym2 V} (he : e ∈ M.1.1) :
    e ∈ G.edgeSet ∧ e ∉ visible G H A := by
  have hu := M.1.2.1.1 _ he
  rw [edgeSet_inf] at hu
  exact ⟨hu.1,(invisible G H A hu.1).mpr ⟨hu.2,
    fun v hv => (mem_sdiff.mp (M.2 e he v hv)).2⟩⟩

private lemma join_matching (hF : IsMatching G F) (M : Inside G H A F k) :
    IsMatching G (M.1.1 ∪ F) := by
  refine ⟨?_,?_⟩
  · intro e he
    rcases mem_union.mp he with h | h
    · exact (inside_clean M h).1
    · exact hF.1 _ h
  · intro e he f hf hn v hv hw
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact M.1.2.1.2 he hf hn hv hw
    · exact mem_free.mp (mem_sdiff.mp (M.2 _ he _ hv)).1 f hf hw
    · exact mem_free.mp (mem_sdiff.mp (M.2 _ hf _ hw)).1 e he hv
    · exact hF.2 he hf hn hv hw

private def trimEquiv (hF : IsMatching G F) (hL : F ⊆ visible G H A) (hk : F.card ≤ k) :
    Outside G H A F k ≃ Inside G H A F (k-F.card) := by
  refine Equiv.ofBijective trim ⟨?_,?_⟩
  · intro J J' h
    have hc : J.1.1 \ F = J'.1.1 \ F := congrArg (fun m => m.1.1) h
    exact Subtype.ext (Subtype.ext ((sdiff_union_of_subset (outside_sub J)).symm.trans
      ((congrArg (· ∪ F) hc).trans (sdiff_union_of_subset (outside_sub J')))))
  · intro M
    have hd : Disjoint M.1.1 F :=
      disjoint_left.mpr fun _ he hf => (inside_clean M he).2 (hL hf)
    have he : visible G H A ∩ (M.1.1 ∪ F) = F := by
      ext e
      rw [mem_inter,mem_union]
      exact ⟨fun h => h.2.resolve_left (fun hm => (inside_clean M hm).2 h.1),
        fun h => ⟨hL h,Or.inr h⟩⟩
    have hc : (M.1.1 ∪ F).card = k := by
      rw [card_union_of_disjoint hd,M.1.2.2,Nat.sub_add_cancel hk]
    exact ⟨⟨⟨_,join_matching hF M,hc⟩,he⟩,Subtype.ext (Subtype.ext (union_sdiff_cancel_right hd))⟩

theorem bundled_coeff (hF : IsMatching G F) (hL : F ⊆ visible G H A) (k : ℕ) :
    bundled G (visible G H A) k F =
      (Polynomial.X ^ F.card * inducedPolynomial (G ⊓ H) (remaining A F)).coeff k := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hk : F.card ≤ k
  · let : Fintype (↑(remaining A F) : Type _) := Fintype.ofFinite _
    rw [ite_eq_left hk,inducedPolynomial,coeff_matchingPolynomial]
    exact Nat.card_congr ((trimEquiv hF hL hk).trans
      (inducedMatchingEquiv (G ⊓ H) (remaining A F) _).symm)
  · rw [ite_eq_right hk]
    have hi : IsEmpty (Outside G H A F k) := ⟨fun J => hk
      ((card_le_card (outside_sub J)).trans_eq J.1.2.2)⟩
    exact Nat.card_of_isEmpty

#print axioms bundled_coeff
end KiwiLean.R552.Profile
