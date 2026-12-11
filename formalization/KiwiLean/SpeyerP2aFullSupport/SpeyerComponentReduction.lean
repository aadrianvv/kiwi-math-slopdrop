module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerComponentCountSplit

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped Classical Polynomial
variable {E : Type*} [Finite E]

theorem actualG_connected_linear_and_constant (M : Matroid E) (hM : CircuitConnected M)
    (hc : cleanGround M) (he : M.E.Nonempty) :
    (actualG M).coeff 0=0 ∧ 0≤(actualG M).coeff 1 := by
  have hn := cleanGround_size_two hc he
  let n := M.E.ncard-2
  obtain ⟨f,hf,hF⟩ := ground_chart_exists M n (by dsimp [n]; omega)
  have ⟨g,N,C⟩ := cleanChart_factor_data M f hf hF hc
  let T := standardCharacters (n+2)
  have hT : Function.Injective T := standardCharacters_injective _
  rw [actualG_connected M hM he (by omega),actualH_eq_chart M f hf hF hc T hT]
  constructor
  · rw [gFromH_coeff,classicalHPoly_constant_zero _ g N C T hT,mul_zero]
  · rw [gFromH_connected_coeff_one]
    exact classicalHPoly_linear_nonnegative _ g N C T hT

theorem actualG_rankSplit {M : Matroid E} {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) (hc : cleanGround M) :
    actualG M = actualG (M ↾ A)*actualG (M ↾ B) := by
  have ha : (M ↾ A).E.Nonempty := h.1
  have hb : (M ↾ B).E.Nonempty := h.2.1
  have hne : M.E.Nonempty := h.2.2.2.1 ▸ ha.mono subset_union_left
  have cA := rankSplit_left_clean h hc
  have cB := rankSplit_left_clean (rankSplit_swap h) hc
  let D := (M ↾ A).disjointSum (M ↾ B) (by simpa using h.2.2.1)
  have e : M=D := rankSplit_eq_disjointSum h
  have H := actualH_disjointSum (M ↾ A) (M ↾ B) (show Disjoint (M ↾ A).E (M ↾ B).E by simpa using h.2.2.1)
    cA cB ha hb (show cleanGround D by rwa [←e])
  change actualH D = _ at H
  rw [←e] at H
  unfold actualG
  rw [ite_eq_right hne.ne_empty,ite_eq_left hc,ite_eq_right ha.ne_empty,ite_eq_left cA,
    ite_eq_right hb.ne_empty,ite_eq_left cB,componentCount_rankSplit h,H,gFromH_mul]

theorem actualG_component_product (M : Matroid E) (hc : cleanGround M) (he : M.E.Nonempty) :
    ∃ Ms : List (Matroid E), (∀ N∈Ms, CircuitConnected N) ∧
      (∀ N∈Ms, (actualG N).coeff 0=0 ∧ 0≤(actualG N).coeff 1) ∧
      actualG M = (Ms.map actualG).prod := by
  induction hk : M.E.ncard using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases hM : CircuitConnected M
    · exact ⟨[M],by simpa using hM,by simpa using actualG_connected_linear_and_constant M hM hc he,by simp⟩
    have H : ¬RankIsConnected M := hM ∘ (rankConnected_iff_circuitConnected M).mp
    unfold RankIsConnected RankConnected at H
    push Not at H
    obtain ⟨A,B,h⟩ := H
    have hA : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
    have hB : B⊆M.E := h.2.2.2.1 ▸ subset_union_right
    have ssA : A ⊂ M.E := by
      apply hA.ssubset_of_ne
      intro eq
      obtain ⟨b,hb⟩ := h.2.1
      have hbA : b∈A := eq.symm ▸ hB hb
      exact Set.disjoint_left.mp h.2.2.1 hbA hb
    have ssB : B ⊂ M.E := by
      apply hB.ssubset_of_ne
      intro eq
      obtain ⟨a,ha⟩ := h.1
      have haB : a∈B := eq.symm ▸ hA ha
      exact Set.disjoint_left.mp h.2.2.1 ha haB
    have lA : A.ncard < n := by rw [←hk]; exact ncard_lt_ncard ssA
    have lB : B.ncard < n := by rw [←hk]; exact ncard_lt_ncard ssB
    obtain ⟨L,hL,cL,eL⟩ := ih A.ncard lA (M ↾ A)
      (rankSplit_left_clean h hc) h.1 (by rw [restrict_ground_eq])
    obtain ⟨R,hR,cR,eR⟩ := ih B.ncard lB (M ↾ B)
      (rankSplit_left_clean (rankSplit_swap h) hc) h.2.1 (by rw [restrict_ground_eq])
    refine ⟨L++R,?_,?_,?_⟩
    · intro N hN
      exact (List.mem_append.mp hN).elim (hL N) (hR N)
    · intro N hN
      exact (List.mem_append.mp hN).elim (cL N) (cR N)
    · rw [actualG_rankSplit h hc,eL,eR,List.map_append,List.prod_append]

theorem actualG_ComponentReduction : ComponentReduction (actualG (E:=E)) := by
  constructor
  · exact actualG_small_ground
  · intro M _
    by_cases h : M.E.Nonempty
    · by_cases hc : cleanGround M
      · exact Or.inr (actualG_component_product M hc h)
      · exact Or.inl (by simp [actualG,h.ne_empty,hc])
    · have h' := Set.not_nonempty_iff_eq_empty.mp h
      exact Or.inr ⟨[],by simp,by simp,by simp [actualG,h']⟩

#print axioms actualG_ComponentReduction
end KiwiLean.Speyer.Structure
