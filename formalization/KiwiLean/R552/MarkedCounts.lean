import KiwiLean.R552.LocalComparison

/-! # The first marked-edge deletion identity

The free-edge sum counts ordered pairs. Each insertable unoriented
edge has exactly two possible first vertices. Marking one of the
t+1 edges of the larger matching is bijective with one legal insertion.
-/

set_option autoImplicit false
open Set Finset
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev LegalEdge (M : Finset (Sym2 V)) := {e : Sym2 V // Insertable G M e}

private def orientedMap (M : Finset (Sym2 V)) (p : OrientedFree G M) :
    {e : Sym2 V × V // Insertable G M e.1 ∧ e.2 ∈ e.1} :=
  let hv := (mem_freeNeighbors G).mp p.2.2
  ⟨(s(p.1.1,p.2.1), p.1.1), insertable_mk.mpr ⟨hv.2,p.1.2,hv.1⟩,
    Sym2.mem_iff.mpr (Or.inl rfl)⟩

private def orientationEquiv (M : Finset (Sym2 V)) :
    OrientedFree G M ≃ {e : Sym2 V × V // Insertable G M e.1 ∧ e.2 ∈ e.1} := by
  refine Equiv.ofBijective (orientedMap G M) ⟨?_,?_⟩
  · intro ⟨u,v⟩ ⟨u',v'⟩ h
    have hu : u = u' := Subtype.ext (congrArg (fun e => e.val.2) h)
    subst u'
    have hv : s(u.1,v.1) = s(u.1,v'.1) := congrArg (fun e => e.val.1) h
    have he : v.1 = v'.1 := by
      rcases Sym2.eq_iff.mp hv with h | h
      · exact h.2
      · exact h.2.trans h.1
    have h' : v = v' := Subtype.ext he
    subst v'
    rfl
  · rintro ⟨⟨e,u⟩,he,hu⟩
    change Insertable G M e at he
    change u ∈ e at hu
    obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hu
    obtain ⟨huv,hu,hv⟩ := insertable_mk.mp he
    exact ⟨⟨⟨u,hu⟩,⟨v,(mem_freeNeighbors G).mpr ⟨hv,huv⟩⟩⟩,rfl⟩

private def firstVertexEquiv (M : Finset (Sym2 V)) :
    {e : Sym2 V × V // Insertable G M e.1 ∧ e.2 ∈ e.1} ≃
      Σ e : LegalEdge G M, (↑(e.1.toFinset) : Type _) where
  toFun p := ⟨⟨p.1.1,p.2.1⟩,⟨p.1.2,Sym2.mem_toFinset.mpr p.2.2⟩⟩
  invFun p := ⟨(p.1.1,p.2.1),p.1.2,Sym2.mem_toFinset.mp p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_freeDegree_eq_twice (M : Finset (Sym2 V)) :
    (∑ u ∈ free M, freeDegree G M u) = 2 * Nat.card (LegalEdge G M) := by
  classical
  have he := Nat.card_congr ((orientationEquiv G M).trans (firstVertexEquiv G M))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_sigma] at he
  have h (e : LegalEdge G M) : Fintype.card (↑(e.1.toFinset) : Type _) = 2 := by
    rw [Fintype.card_coe,e.1.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet e.2.1)]
  simp only [Fintype.card_coe,h,Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  rw [← Finset.sum_coe_sort (free M) (freeDegree G M), Nat.card_eq_fintype_card, mul_comm 2]
  exact he

omit [DecidableRel G.Adj] in
theorem sum_insertable (t : ℕ) :
    (∑ M : SizedMatching G t, Nat.card (LegalEdge G M.1)) =
      (t+1) * matchingCount G (t+1) := by
  classical
  have he := Nat.card_congr (markedEdgeEquiv G t)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_sigma] at he
  simp only [Fintype.card_coe,show ∀ M : SizedMatching G (t+1), M.1.card = t+1 from fun M => M.2.2,
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  rw [matchingCount_eq_card,mul_comm (t+1)]
  simp only [Nat.card_eq_fintype_card]
  exact he.symm

/-- Eq. `A_{t-1}(r)=2t m_t`, shifted so the integer cardinalities stay
nonnegative without extra endpoint cases. -/
theorem deletionStatistic_degree (t : ℕ) :
    deletionStatistic G t (fun r => (r:ℝ)) =
      2 * (↑t + 1) * (matchingCount G (t+1) : ℝ) := by
  rw [deletionStatistic]
  simp only [← Nat.cast_sum,sum_freeDegree_eq_twice]
  have he : (∑ M : SizedMatching G t, 2 * Nat.card (LegalEdge G M.1)) =
      2 * (t+1) * matchingCount G (t+1) := by
    rw [← Finset.mul_sum,sum_insertable,mul_assoc]
  exact_mod_cast he

end KiwiLean.R552
