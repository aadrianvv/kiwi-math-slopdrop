module

public import KiwiLean.SpeyerP2bcSupport.ReceiverBasePacking
public import KiwiLean.SpeyerP2bcSupport.P2cTutteLine

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical ENat

variable {E : Type} [Fintype E]
omit [Fintype E] in
private theorem tutte_indep_card_eq_rank {M : Matroid E} {I : Set E} (hI : M.Indep I) :
    zCard I = zRank M I := by simp [zRank,zCard,hI.eRk_eq_encard]

theorem circuit_complement_rank_one_of_corank_two (N : Matroid E) (hd : N✶.eRank.toNat=2)
    {C : Set E} (hC : N.IsCircuit C) :
    zRank N✶ (N.E\C)=1 ∧ ∀ x∈C, zRank N✶ (insert x (N.E\C))=2 := by
  let G := N.E
  let W := G\C
  have he := rank_corank_ground_card N
  have hcard := zCard_union (disjoint_sdiff_left : Disjoint (N.E\C) C)
  rw [sdiff_union_of_subset hC.subset_ground] at hcard
  have hh := circuit_zRank_add_one hC
  have Ha := zRank_dual_add N (X:=W) sdiff_subset
  rw [sdiff_sdiff_cancel_left hC.subset_ground] at Ha
  have rN : zRank N N.E=(N.eRank.toNat:ℤ) := by rw [zRank,eRk_ground]
  rw [rN] at Ha
  change (N.E.ncard:ℤ)=zCard W+zCard C at hcard
  change zRank N✶ W=1 ∧ _
  have one : zRank N✶ W=1 := by omega
  refine ⟨one,?_⟩
  intro x hx
  have hxW : x∉W := fun h=> h.2 hx
  have hs : insert x W⊆N.E := insert_subset (hC.subset_ground hx) sdiff_subset
  have H := zRank_dual_add N hs
  have Hs : N.E\insert x W=C\{x} := by
    ext e
    simp only [W,G,mem_sdiff,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨by by_contra q; exact hb (Or.inr ⟨ha,q⟩),fun h=> hb (Or.inl h)⟩
    · rintro ⟨ha,hb⟩
      exact ⟨hC.subset_ground ha,by rintro (q|q); exact hb q; exact q.2 ha⟩
  rw [rN,Hs] at H
  have hB := zRank_eq_zCard_of_basis (hC.sdiff_singleton_isBasis hx)
  have ih : zCard (insert x W)=zCard W+1 := by
    rw [zCard_ncard,ncard_insert_of_notMem hxW,zCard_ncard,Nat.cast_add,Nat.cast_one]
  have E : zRank N (C\{x})=zRank N C := (tutte_indep_card_eq_rank (hC.sdiff_singleton_indep hx)).symm.trans hB.symm
  rw [E,ih] at H
  change zRank N✶ (insert x W)=2
  omega

theorem rank_one_closure_complement_circuit (N : Matroid E) (hd : N✶.eRank.toNat=2)
    {x : E} (hx : N✶.IsNonloop x) :
    N.IsCircuit (N.E\N✶.closure {x}) := by
  let A := N✶.closure {x}
  let C := N.E\A
  have hA : A⊆N.E := N✶.closure_subset_ground _
  have hC : C⊆N.E := sdiff_subset
  have he := rank_corank_ground_card N
  have hc := zCard_union (disjoint_sdiff_right : Disjoint A (N.E\A))
  rw [show A ∪ N.E \ A=N.E by rw [union_comm,sdiff_union_of_subset hA],zCard_ncard] at hc
  change (N.E.ncard:ℤ)=zCard A+zCard C at hc
  have ha : zRank N✶ A=1 := by simp [A,zRank,hx.eRk_eq]
  have Hr := zRank_dual_add N (X:=A) hA
  rw [ha,zRank,eRk_ground] at Hr
  change (1:ℤ)+(N.eRank.toNat:ℤ) = zRank N C+zCard A at Hr
  have Hc : zRank N C+1=zCard C := by omega
  change N.IsCircuit C
  apply (isCircuit_iff_dep_forall_sdiff_singleton_indep).mpr
  refine ⟨⟨fun hI=> by have Q := tutte_indep_card_eq_rank hI; omega,hC⟩,?_⟩
  intro y hy
  have h₁ : zRank N✶ (insert y A)=2 := by
    have H := eRk_insert_eq_add_one (M:=N✶) (X:=A) ⟨hy.1,by simpa [A] using hy.2⟩
    unfold zRank
    rw [H,ENat.toNat_add (finite_eRk _ _) (by simp : (1:ℕ∞) ≠ ⊤),ENat.toNat_one]
    change zRank N✶ A+1=2
    omega
  have HH := zRank_dual_add N (X:=insert y A) (insert_subset hy.1 hA)
  have HW : N.E\insert y A=C\{y} := by ext a; simp [C]; tauto
  have yy : y∉A := hy.2
  have hc₁ : zCard (insert y A)=zCard A+1 := by
    rw [zCard_ncard,ncard_insert_of_notMem yy,zCard_ncard,Nat.cast_add,Nat.cast_one]
  have hc₂ : zCard (C\{y})+1=zCard C := by
    simp only [zCard_ncard]
    have K : (C\{y}).ncard+1=C.ncard := ncard_sdiff_singleton_add_one hy
    omega
  rw [HW,hc₁,h₁] at HH
  have ZR : zRank N N.E=(N.eRank.toNat:ℤ) := by rw [zRank,eRk_ground]
  rw [ZR] at HH
  exact independent_of_zRank_eq_zCard (by omega)

#print axioms circuit_complement_rank_one_of_corank_two
#print axioms rank_one_closure_complement_circuit
end KiwiLean.Speyer.Structure.Cells
