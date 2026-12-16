import KiwiLean.R552.GibbsConditioning

/-! # Exact matching partition recurrence in the polynomial ring

Split by the unique selected edge incident to a vertex, or by its
absence. Deleting its endpoints leaves precisely the smaller graph
with those vertices isolated; every remaining matching is unchanged.
-/

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
def matchingAvoidEquiv (A : Finset V) (t : ℕ) :
    SizedMatching (avoidVertices G A) t ≃ {M : SizedMatching G t // A ⊆ free M.1} where
  toFun M := ⟨⟨M.1,((isMatching_avoidVertices G A M.1).mp M.2.1).1,M.2.2⟩,
    ((isMatching_avoidVertices G A M.1).mp M.2.1).2⟩
  invFun M := ⟨M.1.1,(isMatching_avoidVertices G A M.1.1).mpr ⟨M.1.2.1,M.2⟩,M.1.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem sum_test_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    [Fintype {a // p a}] :
    (∑ a, if p a then (1:ℕ) else 0) = Nat.card {a // p a} := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ a : {a // p a}, (1:ℕ) :=
      Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun a => by simp) (fun _ => (1:ℕ))
    _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem matching_partition_test (u : V) {t : ℕ} (M : SizedMatching G t) :
    (1:ℕ) = (if u ∈ free M.1 then 1 else 0) +
      ∑ v ∈ G.neighborFinset u, (if s(u,v) ∈ M.1 then 1 else 0) := by
  by_cases hu : u ∈ free M.1
  · have hn (v : V) : s(u,v) ∉ M.1 :=
      fun h => mem_free.mp hu _ h (Sym2.mem_iff.mpr (Or.inl rfl))
    simp only [hu,ite_true,hn,ite_false,Finset.sum_const_zero,add_zero]
  · have hcv : u ∈ covered M.1 := by simpa [free] using hu
    obtain ⟨e,he,huE⟩ := mem_covered.mp hcv
    obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp huE
    have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr (M.2.1.1 _ he)
    have hsum : ∑ w ∈ G.neighborFinset u, (if s(u,w) ∈ M.1 then (1:ℕ) else 0) = 1 := calc
      _ = (if s(u,v) ∈ M.1 then (1:ℕ) else 0) := by
        apply Finset.sum_eq_single v
        · intro w _ hvw
          have hno : s(u,w) ∉ M.1 := by
            intro hw
            have hh := M.2.1.eq_of_incident hw he (v := u)
              (Sym2.mem_iff.mpr (Or.inl rfl)) (Sym2.mem_iff.mpr (Or.inl rfl))
            rcases Sym2.eq_iff.mp hh with hh | hh
            · exact hvw hh.2
            · exact hvw (hh.2.trans hh.1)
          simp [hno]
        · exact fun h => (h hv).elim
      _ = _ := by simp [he]
    rw [hsum]
    simp only [hu,ite_false,zero_add]

theorem matchingCount_vertex_partition (u : V) (t : ℕ) :
    matchingCount G (t+1) = matchingCount (avoidVertices G {u}) (t+1) +
      ∑ v ∈ G.neighborFinset u, matchingCount (avoidVertices G {u,v}) t := by
  have H : matchingCount G (t+1) =
      ∑ M : SizedMatching G (t+1), ((if u ∈ free M.1 then (1:ℕ) else 0) +
        ∑ v ∈ G.neighborFinset u, (if s(u,v) ∈ M.1 then (1:ℕ) else 0)) := calc
    _ = ∑ _M : SizedMatching G (t+1), (1:ℕ) := by simp [matchingCount_eq_card]
    _ = _ := Finset.sum_congr rfl (fun M _ => matching_partition_test G u M)
  rw [Finset.sum_add_distrib] at H
  rw [H]
  congr 1
  · calc
      _ = ∑ M : SizedMatching G (t+1), (if ({u} : Finset V) ⊆ free M.1 then (1:ℕ) else 0) :=
        Finset.sum_congr rfl fun M _ => by simp
      _ = _ := (sum_test_card _).trans (Nat.card_congr (matchingAvoidEquiv G {u} (t+1))).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have he (M : SizedMatching G t) : Insertable G M.1 s(u,v) ↔ ({u,v} : Finset V) ⊆ free M.1 := by
      simp only [insertable_mk,(G.mem_neighborFinset _ _).mp hv,true_and,
        Finset.insert_subset_iff,Finset.singleton_subset_iff]
    rw [sum_test_card]
    exact (Nat.card_congr (insertOneEquiv (e := s(u,v)) G t)).trans
      ((Nat.card_congr (Equiv.subtypeEquivRight he)).trans
        (Nat.card_congr (matchingAvoidEquiv G {u,v} t)).symm)

theorem matchingPolynomial_vertex_partition (u : V) :
    matchingPolynomial G = matchingPolynomial (avoidVertices G {u}) +
      X * ∑ v ∈ G.neighborFinset u, matchingPolynomial (avoidVertices G {u,v}) := by
  ext t
  cases t with
  | zero => simp
  | succ t =>
    simpa only [coeff_matchingPolynomial,coeff_add,coeff_X_mul,Polynomial.finsetSum_coeff,
      Nat.succ_eq_add_one] using matchingCount_vertex_partition G u t

omit [DecidableRel G.Adj] [DecidableEq V] in
@[simp] theorem matchingPolynomial_bot : matchingPolynomial (⊥ : SimpleGraph V) = 1 := by
  ext t
  cases t with
  | zero => simp
  | succ t =>
    have H : IsEmpty (SizedMatching (⊥ : SimpleGraph V) (t+1)) := ⟨fun M => by
      have hn : 0 < M.1.card := by rw [M.2.2]; omega
      obtain ⟨e,he⟩ := Finset.card_pos.mp hn
      have h := M.2.1.1 e he
      simp at h⟩
    simp [matchingCount,Polynomial.coeff_one]

#print axioms matchingPolynomial_vertex_partition

end KiwiLean.R552
