module

public import KiwiLean.SpeyerP2bcSupport.P2cSelectCrossShores
public import KiwiLean.SpeyerP2bcSupport.P2cRankSixMaskInstances

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

theorem eleven_class_side (M : Matroid E) {C A B : Set E} (hC : M.IsCircuit C)
    (hc : C.ncard=5) (ag : A⊆M.E\C) (_bg : B⊆M.E\C) (b0 : B.Nonempty)
    (ar : zRank M (C∪A)=5) (cross : ∀ a∈A,∀ b∈B,zRank M (C∪{a,b})=6) :
    (∀ a∈A,(M ／ C).IsNonloop a) ∧ (∀ a∈A,∀ b∈A,a≠b→(M ／ C).IsCircuit {a,b}) := by
  let Q := M ／ C
  have Qg : Q.E=M.E\C := rfl
  have rC : zRank M C=4 := by
    have H := circuit_zRank_add_one hC
    rw [zCard_ncard,hc] at H
    omega
  have rA : zRank Q A=1 := by
    have H := zRank_contract_add M hC.subset_ground ag
    rw [union_comm A C,ar,rC] at H
    change zRank Q A+4=5 at H
    omega
  have noLoop (a : E) (ha : a∈A) : Q.IsNonloop a := by
    obtain ⟨b,hb⟩ := b0
    have H := zRank_insert_upper M b (insert a C)
    have E₀ : insert b (insert a C)=C∪{a,b} := by
      ext k; simp only [mem_insert_iff,mem_singleton_iff,mem_union]; tauto
    rw [E₀,cross a ha b hb] at H
    have K := zRank_contract_add M hC.subset_ground (singleton_subset_iff.mpr (ag ha))
    rw [show ({a}:Set E)∪C=insert a C by ext i; simp,rC] at K
    have haG : a∈Q.E := Qg.symm ▸ ag ha
    rcases Q.isLoop_or_isNonloop a haG with h|h
    · have hq : zRank Q ({a}:Set E)=0 := by simp [zRank,h.eRk_eq]
      change zRank Q ({a}:Set E)+4=zRank M (insert a C) at K
      omega
    · exact h
  refine ⟨noLoop,?_⟩
  intro a ha b hb hab
  have hPair : ({a,b}:Set E)⊆Q.E := pair_subset (noLoop a ha).mem_ground (noLoop b hb).mem_ground
  have hRank := zRank_mono Q (pair_subset ha hb)
  change zRank Q ({a,b}:Set E)≤ zRank Q A at hRank
  have N : ¬Q.Indep {a,b} := by
    intro I
    have r := zRank_eq_zCard_of_basis I.isBasis_self
    rw [zCard_ncard,ncard_pair hab] at r
    omega
  obtain ⟨J,hJ,hCj⟩ := ((not_indep_iff hPair).mp N).exists_isCircuit_subset
  have J2 : 2≤ J.ncard := by
    by_contra! h
    obtain ⟨x,hx⟩ := hCj.nonempty
    have Eq := Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hx) (by rw [ncard_singleton]; omega)
    have i : x=a ∨ x=b := by simpa using hJ hx
    have nx : Q.IsNonloop x := i.elim (fun h=> h.symm ▸ noLoop a ha) (fun h=> h.symm ▸ noLoop b hb)
    exact hCj.not_indep (Eq ▸ nx.indep)
  exact (Set.eq_of_subset_of_ncard_le hJ (by rw [ncard_pair hab]; exact J2)) ▸ hCj

theorem eleven_quotient_controls {M : Matroid E} (P : ElevenCircuitPattern M) :
    ((∀ a∈P.A,(M ／ P.C).IsNonloop a) ∧ (∀ a∈P.A,∀ b∈P.A,a≠b→(M ／ P.C).IsCircuit {a,b})) ∧
    ((∀ a∈P.B,(M ／ P.C).IsNonloop a) ∧ (∀ a∈P.B,∀ b∈P.B,a≠b→(M ／ P.C).IsCircuit {a,b})) ∧
    (∀ a∈P.A,∀ b∈P.B,¬(M ／ P.C).IsCircuit {a,b}) := by
  have ag : P.A⊆M.E\P.C := subset_sdiff.mpr ⟨P.Aind.subset_ground,P.CA.symm⟩
  have bg : P.B⊆M.E\P.C := subset_sdiff.mpr ⟨P.Bind.subset_ground,P.CB.symm⟩
  have a0 : P.A.Nonempty := (ncard_pos (s:=P.A)).mp (by rw [P.Acard]; decide)
  have b0 : P.B.Nonempty := (ncard_pos (s:=P.B)).mp (by rw [P.Bcard]; decide)
  refine ⟨eleven_class_side M P.Ccir P.Ccard ag bg b0 P.Arank P.cross,
    eleven_class_side M P.Ccir P.Ccard bg ag a0 P.Brank (fun b hb a ha=> by rw [pair_comm]; exact P.cross a ha b hb),?_⟩
  intro a ha b hb hC
  have hab : a≠b := fun eq=> disjoint_left.mp P.AB ha (eq.symm ▸ hb)
  have R := circuit_zRank_add_one hC
  rw [zCard_ncard,ncard_pair hab] at R
  have RC := circuit_zRank_add_one P.Ccir
  rw [zCard_ncard,P.Ccard] at RC
  have hP := zRank_contract_add M P.Ccir.subset_ground (pair_subset (ag ha) (bg hb))
  rw [union_comm ({a,b}:Set E) P.C,P.cross a ha b hb] at hP
  omega

#print axioms eleven_quotient_controls
end KiwiLean.Speyer.Structure.Cells
