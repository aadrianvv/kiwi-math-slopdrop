module

public import KiwiLean.SpeyerP2bcSupport.P2bSaturatedCrosscut
public import KiwiLean.SpeyerP2bcSupport.P2bBalancedTop
public import KiwiLean.SpeyerP2bcSupport.P2bCrowdComponents

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem rankTop_balanced_atom (M : Matroid E) (hG : balancedSaturated M M.E)
    (hN : ∀ X ⊆ M.E,zCard X ≤ 2*zRank M X)
    (hm : CircuitConnected M) (he : M.E.Nonempty)
    (hmin : ∀ X ⊂ M.E, balancedSaturated M X → X=∅) : rankTop M = 1 := by
  have hc := balanced_clean M hG hN
  have h2 := cleanGround_size_two hc he
  let n := M.E.ncard-2
  obtain ⟨f,hfi,hf⟩ := ground_chart_exists M n (by dsimp [n]; omega)
  let N := M.comap f
  have hg := chart_ground M f hf
  have hbal : M.E.ncard=2*M.eRank.toNat := by
    have H := hG.2
    rw [zCard_ncard,zRank,eRk_ground] at H
    exact_mod_cast H
  have eN : n+2=2*N.eRank.toNat := by rw [chart_rank M f hf,←hbal]; dsimp [n]; omega
  rw [←rankTop_chart_connected M f hfi hf hc hm,
    rankTop_balanced_connected_fin N hg (chart_circuit_connected M hm f hfi hf)
      (chart_clean M f hfi hf hc) eN,ite_eq_left]
  intro X hx hne
  have hy : f '' X ⊂ M.E := by
    rw [←hf,←image_univ]
    exact (hfi.injOn.image_ssubset_image_iff (subset_univ X) Subset.rfl).mpr (hg ▸ hx)
  have hcX := ncard_image_of_injective X hfi
  have hrX : zRank M (f '' X)=zRank N X := by simp [zRank,N]
  have H := hN (f '' X) hy.subset
  change (((f '' X).ncard : ℕ) : ℤ) ≤ _ at H
  rw [hcX,hrX] at H
  by_contra! h
  have Q : balancedSaturated M (f '' X) := ⟨hy.subset,by
    change (((f '' X).ncard : ℕ) : ℤ) = _
    rw [hcX,hrX]
    omega⟩
  exact (hne.image f).ne_empty (hmin _ hy Q)

theorem signedRankTop_empty (M : Matroid E) (h : M.E=∅) :
    (-1:ℝ)^(circuitComponentCount M) * rankTop M = 1 := by
  have he : IsEmpty M.E := ⟨fun x => by simpa [h] using x.2⟩
  let : IsEmpty M.E := he
  let : IsEmpty (Quotient (circuitSetoid M)) := by
    constructor
    intro q
    exact Quotient.inductionOn q isEmptyElim
  have hr : M.eRank=0 := by rw [←eRk_ground,h,eRk_empty]
  simp [circuitComponentCount,rankTop,actualG,h,hr]

theorem saturated_partition_signed_top (s : Finset (Set E)) (M : Matroid E)
    (hM : balancedSaturated M M.E) (hn : ∀ X ⊆ M.E,zCard X ≤ 2*zRank M X)
    (hG : (⋃ A ∈ s,A)=M.E)
    (hd : (s : Set (Set E)).PairwiseDisjoint id)
    (hA : ∀ A∈s,balancedSaturated M A ∧ A.Nonempty ∧
        ∀ X ⊂ A, balancedSaturated M X → X=∅) :
    (-1:ℝ)^(circuitComponentCount M) * rankTop M = (-1:ℝ)^s.card := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    have H : M.E=∅ := by simpa using hG.symm
    simpa using signedRankTop_empty M H
  | @insert A s hAs ih =>
    let B : Set E := ⋃ U ∈ s,U
    have hAB : A ∪ B = M.E := by simpa only [Finset.set_biUnion_insert,B] using hG
    have hd' : Disjoint A B := by
      apply Set.disjoint_left.mpr
      intro x hxA hxB
      obtain ⟨U,hU,hxU⟩ := mem_iUnion₂.mp hxB
      exact Set.disjoint_left.mp (hd (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hU) (fun e => hAs (e.symm ▸ hU))) hxA hxU
    have hSatB : balancedSaturated M B := by
      let g (t : Finset (Set E)) := ⋃ U ∈ t,U
      suffices H : ∀ t ⊆ s, balancedSaturated M (g t) from H s (by rfl)
      intro t ht
      induction t using Finset.induction_on with
      | empty => exact ⟨by simp [g],by simp [g,zCard,zRank]⟩
      | @insert V t _ iht =>
        rw [show g (insert V t)=V∪g t by simp [g,Finset.set_biUnion_insert]]
        exact (balancedSaturated_modular M hn
          (hA V (Finset.mem_insert_of_mem (ht (Finset.mem_insert_self _ _)))).1
          (iht (fun _ hx => ht (Finset.mem_insert_of_mem hx)))).1
    have hSatA := hA A (Finset.mem_insert_self _ _)
    have hB (U : Set E) (hU : U ⊆ B) :
        balancedSaturated (M ↾ B) U ↔ balancedSaturated M U := by
      unfold balancedSaturated
      rw [restrict_ground_eq]
      simp only [hU,hU.trans hSatB.1,true_and,zRank,restrict_eRk_eq _ hU]
    have hA' (U : Set E) (hU : U ⊆ A) :
        balancedSaturated (M ↾ A) U ↔ balancedSaturated M U := by
      unfold balancedSaturated
      rw [restrict_ground_eq]
      simp only [hU,hU.trans hSatA.1.1,true_and,zRank,restrict_eRk_eq _ hU]
    have hRA : rankTop (M ↾ A)=1 := by
      apply rankTop_balanced_atom (M ↾ A) (balanced_restrict_ground M hSatA.1)
        (balanced_restrict_inequality M hSatA.1.1 hn) (balanced_atom_connected M hn hSatA.1 hSatA.2.2)
        (show (M ↾ A).E.Nonempty from hSatA.2.1)
      intro X hX hSatX
      exact hSatA.2.2 X hX ((hA' X hX.subset).mp hSatX)
    have hCA : circuitComponentCount (M ↾ A)=1 :=
      connected_component_count_one _ (balanced_atom_connected M hn hSatA.1 hSatA.2.2) hSatA.2.1
    rcases B.eq_empty_or_nonempty with hB₀ | hBn
    · have hss : s=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro U hU
        obtain ⟨x,hx⟩ := (hA U (Finset.mem_insert_of_mem hU)).2.1
        exact (show x ∉ B by simp [hB₀]) (mem_iUnion₂.mpr ⟨U,hU,hx⟩)
      have e : A=M.E := by simpa [hB₀] using hAB
      have Krestr : M ↾ A = M := by rw [e,restrict_ground_eq_self]
      rw [Krestr] at hRA hCA
      simp [hRA,hCA,hss]
    · have hSplit := balanced_saturated_rankSplit M hM hSatA.1 hSatB hSatA.2.1 hBn hd' hAB
      have hR := ih (M ↾ B) (balanced_restrict_ground M hSatB)
        (balanced_restrict_inequality M hSatB.1 hn) rfl
        (fun _ hU _ hV hne => hd (Finset.mem_insert_of_mem hU) (Finset.mem_insert_of_mem hV) hne) (by
          intro U hU
          have hUB : U⊆B := fun _ hx => mem_iUnion₂.mpr ⟨U,hU,hx⟩
          have H := hA U (Finset.mem_insert_of_mem hU)
          exact ⟨(hB U hUB).mpr H.1,H.2.1,
            fun X hX hXsat => H.2.2 X hX ((hB X (hX.subset.trans hUB)).mp hXsat)⟩)
      rw [componentCount_rankSplit hSplit,rankTop_mul_on_rankSplit M hSplit (balanced_clean M hM hn),
        hCA,hRA,one_mul,pow_add,mul_assoc,hR,Finset.card_insert_of_notMem hAs,Nat.add_comm]
      rw [pow_add]

theorem balanced_atomic_cover_of_rankTop_ne_zero (M : Matroid E)
    (hM : balancedSaturated M M.E) (hn : ∀ X ⊆ M.E,zCard X ≤ 2*zRank M X)
    (hp : rankTop M ≠ 0) :
    ∀ x∈M.E, ∃ A, x∈A ∧ balancedSaturated M A ∧
       ∀ X ⊂ A, balancedSaturated M X → X=∅ := by
  induction hcard : M.E.ncard using Nat.strong_induction_on generalizing M with
  | h k ih =>
    intro x hx
    by_cases hc : CircuitConnected M
    · refine ⟨M.E,hx,hM,?_⟩
      intro X hX hSat
      by_contra he
      apply hp
      apply rankTop_zero_of_crowded_proper M hc X hX (Set.nonempty_iff_ne_empty.mpr he)
      have A := hSat.2
      have B := hM.2
      change ((X.ncard : ℤ)) = _ at A
      change ((M.E.ncard : ℤ)) = _ at B
      omega
    · have hnot : ¬RankIsConnected M := hc ∘ (rankConnected_iff_circuitConnected M).mp
      unfold RankIsConnected RankConnected at hnot
      push Not at hnot
      obtain ⟨U,V,hS⟩ := hnot
      have hU : U⊆M.E := hS.2.2.2.1 ▸ subset_union_left
      have hV : V⊆M.E := hS.2.2.2.1 ▸ subset_union_right
      have zU := hn U hU
      have zV := hn V hV
      have R := hS.2.2.2.2
      have C := zCard_union hS.2.2.1
      rw [hS.2.2.2.1,hM.2] at C
      have sU : balancedSaturated M U := ⟨hU,by omega⟩
      have sV : balancedSaturated M V := ⟨hV,by omega⟩
      rw [rankTop_mul_on_rankSplit M hS (balanced_clean M hM hn)] at hp
      obtain ⟨pU,pV⟩ := mul_ne_zero_iff.mp hp
      have local_cover (T : Set E) (hT : balancedSaturated M T)
          (hproper : T ⊂ M.E) (pT : rankTop (M ↾ T) ≠ 0) (hxT : x∈T) :
          ∃ A, x∈A ∧ balancedSaturated M A ∧ ∀ X ⊂ A, balancedSaturated M X → X=∅ := by
        have hLT : (M ↾ T).E.ncard < k := by
          rw [restrict_ground_eq,←hcard]
          exact ncard_lt_ncard hproper
        obtain ⟨A,hxA,hSA,hAm⟩ := ih _ hLT (M ↾ T) (balanced_restrict_ground M hT)
          (balanced_restrict_inequality M hT.1 hn) pT rfl x hxT
        have hAT : A ⊆ T := hSA.1
        have H (X : Set E) (hX : X⊆T) :
            balancedSaturated (M ↾ T) X ↔ balancedSaturated M X := by
          unfold balancedSaturated
          rw [restrict_ground_eq]
          simp only [hX,hX.trans hT.1,true_and,zRank,restrict_eRk_eq _ hX]
        exact ⟨A,hxA,(H A hAT).mp hSA,fun X hX hXS => hAm X hX ((H X (hX.subset.trans hAT)).mpr hXS)⟩
      have H : x∈U ∪ V := hS.2.2.2.1.symm ▸ hx
      rcases H with hxu|hxv
      · apply local_cover _ sU _ pU hxu
        refine hU.ssubset_of_ne ?_
        intro e
        obtain ⟨v,hv⟩ := hS.2.1
        have vU : v∈U := e.symm ▸ hV hv
        exact Set.disjoint_left.mp hS.2.2.1 vU hv
      · apply local_cover _ sV _ pV hxv
        refine hV.ssubset_of_ne ?_
        intro e
        obtain ⟨u,hu⟩ := hS.1
        have uV : u∈V := e.symm ▸ hU hu
        exact Set.disjoint_left.mp hS.2.2.1 hu uV


theorem balanced_signed_top_eq_mobius (M : Matroid E)
    [hM : Fact (balancedSaturated M M.E)]
    [hn : Fact (∀ X ⊆ M.E,zCard X ≤ 2*zRank M X)] :
    (-1:ℝ)^(circuitComponentCount M) * rankTop M = (saturatedMobiusFull M : ℝ) := by
  classical
  rw [saturatedMobiusFull_eq_atomSets M]
  by_cases h : (⋃ B ∈ saturatedAtomSets M,B)=M.E
  · rw [ite_eq_left h]
    push_cast
    exact saturated_partition_signed_top (saturatedAtomSets M) M hM.out hn.out h
      (saturatedAtomSets_pairwiseDisjoint M) (fun A hA => (mem_saturatedAtomSets_iff M A).mp hA)
  · rw [ite_eq_right h,Int.cast_zero]
    suffices he : rankTop M=0 by rw [he,mul_zero]
    by_contra hp
    apply h
    apply Subset.antisymm
    · intro x hx
      obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp hx
      exact ((mem_saturatedAtomSets_iff M A).mp hA).1.1 hxA
    · intro x hx
      obtain ⟨A,hxA,hA,hMin⟩ := balanced_atomic_cover_of_rankTop_ne_zero M hM.out hn.out hp x hx
      exact mem_iUnion₂.mpr ⟨A,(mem_saturatedAtomSets_iff M A).mpr ⟨hA,⟨x,hxA⟩,hMin⟩,hxA⟩


/-- All signed top contributions of the balanced terminal intervals cancel
above the minimum, except when the minimum is the endpoint. -/
theorem balanced_terminal_sum (M : Matroid E)
    [hM : Fact (balancedSaturated M M.E)]
    [hn : Fact (∀ X ⊆ M.E,zCard X ≤ 2*zRank M X)]
    (A : Saturated M) :
    letI : Fintype (Saturated M) := Fintype.ofFinite _
    ∑ F ∈ Finset.univ.filter (A ≤ ·),
      (-1:ℝ)^(circuitComponentCount (M ／ F.val)) * rankTop (M ／ F.val)
    = if A.val = M.E then 1 else 0 := by
  classical
  let : Fintype (Saturated M) := Fintype.ofFinite _
  have K (F : Saturated M) :
      (-1:ℝ)^(circuitComponentCount (M ／ F.val)) * rankTop (M ／ F.val) =
      (saturatedMobius M F ⟨M.E,hM.out⟩ : ℝ) := by
    let hb' : Fact (balancedSaturated (M ／ F.val) (M ／ F.val).E) :=
      ⟨balanced_contract_ground M F⟩
    let hn' : Fact (∀ Y⊆(M ／ F.val).E,zCard Y≤2*zRank (M ／ F.val) Y) :=
      ⟨balanced_contract_inequality M F⟩
    rw [balanced_signed_top_eq_mobius]
    exact congrArg (fun z : ℤ => (z:ℝ)) (saturatedMobius_contract M F).symm
  simp only [K]
  have H := saturatedMobius_upper M A
  exact_mod_cast H


#print axioms rankTop_balanced_atom
#print axioms saturated_partition_signed_top
#print axioms balanced_signed_top_eq_mobius
#print axioms balanced_terminal_sum
end KiwiLean.Speyer.Structure.Cells
