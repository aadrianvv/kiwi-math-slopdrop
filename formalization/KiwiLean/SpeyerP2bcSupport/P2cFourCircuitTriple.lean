module

public import KiwiLean.SpeyerP2bcSupport.P2cFourCircuitCrossProof

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem nonloop_of_pair_circuit {P : Matroid E} {a b : E} (hab : a≠b)
    (h : P.IsCircuit {a,b}) : P.IsNonloop a := by
  apply indep_singleton.mp
  apply h.ssubset_indep
  refine (singleton_subset_iff.mpr (by simp)).ssubset_of_ne ?_
  intro q
  exact hab.symm (by simpa using show b∈({a}:Set E) from q.symm ▸ (by simp))

theorem shared_pair_circuits_triple_rank (P : Matroid E) {a b c : E} (hab : a≠b) (hac : a≠c)
    (h₁ : P.IsCircuit {a,b}) (h₂ : P.IsCircuit {a,c}) :
    zRank P ({a,b,c}:Set E)=1 := by
  have ha := nonloop_of_pair_circuit hab h₁
  have hb := (ha.closure_eq_closure_iff_isCircuit_of_ne hab).mpr h₁
  have hc := (ha.closure_eq_closure_iff_isCircuit_of_ne hac).mpr h₂
  have hs : ({a,b,c}:Set E)⊆P.closure {a} := by
    refine insert_subset (P.mem_closure_self a) (pair_subset ?_ ?_)
    · exact hb.symm ▸ P.mem_closure_self b (h₁.subset_ground (by simp))
    · exact hc.symm ▸ P.mem_closure_self c (h₂.subset_ground (by simp))
  have q₁ := zRank_mono P hs
  have q₂ := zRank_mono P (singleton_subset_iff.mpr (show a∈({a,b,c}:Set E) by simp))
  have hr : zRank P ({a}:Set E)=1 := by simp [zRank,ha.eRk_eq]
  have hr' : zRank P (P.closure {a})=1 := by simpa [zRank] using hr
  omega

theorem two_circuits_over_pair_force_span (M : Matroid E) {T : Set E} {a b c : E}
    (ht : M.Indep T) (ht2 : T.ncard=2) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hu : M.Indep {a,b,c}) (hd : Disjoint T ({a,b,c}:Set E))
    (h₁ : M.IsCircuit (T∪{a,b})) (h₂ : M.IsCircuit (T∪{a,c})) :
    T⊆M.closure ({a,b,c}:Set E) := by
  let U : Set E := {a,b,c}
  have sub1 : ({a,b}:Set E)⊆U := by simp [U,insert_subset_iff]
  have sub2 : ({a,c}:Set E)⊆U := by simp [U,insert_subset_iff]
  have d1 := hd.mono_right sub1
  have d2 := hd.mono_right sub2
  have pp (J : Set E) (hh : M.IsCircuit (T∪J)) (hn : J.Nonempty) (hj : Disjoint T J) :
      (M ／ T).IsCircuit J := by
    have Hs : T⊂T∪J := by
      refine subset_union_left.ssubset_of_ne ?_
      intro eq
      obtain ⟨i,hi⟩ := hn
      exact disjoint_left.mp hj (eq.symm ▸ (Or.inr hi : i∈T∪J)) hi
    have H := hh.contract_isCircuit Hs
    rwa [union_sdiff_cancel_left hj.inter_eq.subset] at H
  have hr := shared_pair_circuits_triple_rank (M ／ T) hab hac
    (pp {a,b} h₁ ⟨a,by simp⟩ d1) (pp {a,c} h₂ ⟨a,by simp⟩ d2)
  change zRank (M ／ T) U=1 at hr
  have HU : U⊆M.E\T := subset_sdiff.mpr ⟨hu.subset_ground,hd.symm⟩
  have HH := zRank_contract_add M ht.subset_ground HU
  have nT : zRank M T=2 := by rw [←KiwiLean.Speyer.Penultimate.zCard_indep_eq_zRank ht,zCard_ncard,ht2]; rfl
  have nU : U.ncard=3 := by
    rw [show U=insert a ({b,c}:Set E) from rfl,ncard_insert_of_notMem (by simp [hab,hac]),ncard_pair hbc]
  have rU : zRank M U=3 := by
    rw [←KiwiLean.Speyer.Penultimate.zCard_indep_eq_zRank hu,zCard_ncard]
    change (U.ncard:ℤ)=3
    rw [nU]; rfl
  have hrk : zRank M (U∪T)=zRank M U := by omega
  have hEQ : M.eRk (U∪T)=M.eRk U := by
    rw [←ENat.natCast_toNat (finite_eRk M (U∪T)),←ENat.natCast_toNat (finite_eRk M U)]
    unfold zRank at hrk
    exact_mod_cast hrk
  have hCL := (M.isRkFinite_of_finite (Set.toFinite U)).closure_eq_closure_of_subset_of_eRk_ge_eRk subset_union_left hEQ.le
  intro i hi
  rw [hCL]
  exact M.mem_closure_of_mem (Or.inr hi) (union_subset hu.subset_ground ht.subset_ground)

#print axioms two_circuits_over_pair_force_span
end KiwiLean.Speyer.Structure.Cells
