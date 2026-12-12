module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteCrosscut
public import KiwiLean.SpeyerP2bcSupport.P2bSaturatedLattice
public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualG

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

abbrev Saturated (M : Matroid E) := {X // balancedSaturated M X}

section
variable (M : Matroid E)
variable [hn : Fact (∀ X⊆M.E,zCard X≤2*zRank M X)]
variable [hb : Fact (balancedSaturated M M.E)]

noncomputable local instance : Fintype (Saturated M) := Fintype.ofFinite _
local instance : Lattice (Saturated M) :=
  Subtype.lattice (fun {_ _} hA hB => (balancedSaturated_modular M hn.out hA hB).1)
    (fun {_ _} hA hB => (balancedSaturated_modular M hn.out hA hB).2.1)

local instance : OrderBot (Saturated M) where
  bot := ⟨∅,empty_subset _,by simp [zCard,zRank]⟩
  bot_le _ := empty_subset _
local instance : OrderTop (Saturated M) where
  top := ⟨M.E,hb.out⟩
  le_top X := X.2.1

omit hb in
theorem saturated_sup_val (s : Finset (Saturated M)) :
    ((s.sup id : Saturated M) : Set E) = ⋃ X ∈ s, (X : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert a s ha ih =>
    rw [Finset.sup_insert,Finset.set_biUnion_insert,←ih]
    rfl

omit [Finite E] hn hb in
theorem saturated_atom_min {A : Saturated M} (hA : (⊥ : Saturated M) ⋖ A) :
    A.val.Nonempty ∧ ∀ X ⊂ A.val, balancedSaturated M X → X=∅ := by
  constructor
  · apply Set.nonempty_iff_ne_empty.mpr
    intro h
    exact hA.lt.ne (Subtype.ext h.symm)
  · intro X hXA hXS
    by_contra hX
    have H₁ : (⊥ : Saturated M) < ⟨X,hXS⟩ :=
      lt_of_le_of_ne bot_le (fun e => hX (congrArg Subtype.val e).symm)
    have H₂ : (⟨X,hXS⟩ : Saturated M) < A := hXA
    exact hA.2 H₁ H₂

theorem saturated_atoms_cover_irredundant
    (s : Finset (Saturated M)) (hs : s ⊆ intervalAtoms (⊥ : Saturated M) ⊤)
    (hcover : (⊥ : Saturated M) ⊔ s.sup id = ⊤) :
    s = intervalAtoms (⊥ : Saturated M) ⊤ := by
  classical
  apply Finset.Subset.antisymm hs
  intro A hA
  obtain ⟨hAn,hAm⟩ := saturated_atom_min M ((mem_intervalAtoms.mp hA).1)
  obtain ⟨x,hx⟩ := hAn
  rw [bot_sup_eq] at hcover
  have H := congrArg Subtype.val hcover
  change ((s.sup id : Saturated M) : Set E)=M.E at H
  rw [saturated_sup_val M s] at H
  have hx' : x∈⋃ B∈s,(B : Set E) := H.symm ▸ A.2.1 hx
  obtain ⟨B,hB,xB⟩ := mem_iUnion₂.mp hx'
  by_cases e : A=B
  · exact e.symm ▸ hB
  · have hBm := (saturated_atom_min M (mem_intervalAtoms.mp (hs hB)).1).2
    exact False.elim (disjoint_left.mp (balancedSaturated_atomic_disjoint M hn.out A.2 B.2
      hAm hBm (fun e₀=> e (Subtype.ext e₀))) hx xB)

theorem balanced_crosscut_top :
    let A := intervalAtoms (⊥ : Saturated M) ⊤
    crosscut (⊥ : Saturated M) ⊤ =
      if (⋃ B ∈ A, (B : Set E)) = M.E then (-1 : ℤ)^A.card else 0 := by
  classical
  intro A
  rw [crosscut_eq_sign_of_irredundant _ _ (saturated_atoms_cover_irredundant M),bot_sup_eq]
  have H : A.sup id = (⊤ : Saturated M) ↔ (⋃ B ∈ A,(B : Set E))=M.E := by
    constructor
    · intro h
      rw [←saturated_sup_val M A,h]
      rfl
    · intro h
      apply Subtype.ext
      rw [saturated_sup_val M A]
      exact h
  change (if A.sup id = (⊤ : Saturated M) then (-1 : ℤ)^A.card else 0) = _
  rw [if_congr H rfl rfl]


omit [Finite E] hn hb in
theorem saturated_covBy_of_min {A : Saturated M} (hA : A.val.Nonempty)
    (hm : ∀ X ⊂ A.val, balancedSaturated M X → X=∅) :
    (⊥ : Saturated M) ⋖ A := by
  refine ⟨lt_of_le_of_ne bot_le (fun e => hA.ne_empty ((congrArg Subtype.val e).symm)),?_⟩
  intro X hx hxa
  have H := hm X.val hxa X.2
  exact hx.ne (Subtype.ext H.symm)

theorem saturated_atom_cover_iff :
    (⋃ B ∈ intervalAtoms (⊥ : Saturated M) ⊤, (B : Set E)) = M.E ↔
      ∀ x∈M.E, ∃ A, x∈A ∧ balancedSaturated M A ∧
        ∀ X ⊂ A, balancedSaturated M X → X=∅ := by
  classical
  constructor
  · intro h x hx
    have H : x∈⋃ B ∈ intervalAtoms (⊥ : Saturated M) ⊤, (B : Set E) := h.symm ▸ hx
    obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp H
    exact ⟨A.val,hxA,A.2,(saturated_atom_min M (mem_intervalAtoms.mp hA).1).2⟩
  · intro h
    apply Subset.antisymm
    · intro x hx
      obtain ⟨A,_,hxA⟩ := mem_iUnion₂.mp hx
      exact A.2.1 hxA
    · intro x hx
      obtain ⟨A,hxA,hA,hm⟩ := h x hx
      let B : Saturated M := ⟨A,hA⟩
      exact mem_iUnion₂.mpr ⟨B,mem_intervalAtoms.mpr
        ⟨saturated_covBy_of_min M (show B.val.Nonempty from ⟨x,hxA⟩) hm, le_top⟩,hxA⟩


noncomputable def saturatedMobius (A B : Saturated M) : ℤ := crosscut A B

noncomputable def saturatedAtomSets : Finset (Set E) :=
  (intervalAtoms (⊥ : Saturated M) ⊤).map ⟨Subtype.val,Subtype.val_injective⟩

theorem mem_saturatedAtomSets_iff (A : Set E) :
    A∈saturatedAtomSets M ↔ balancedSaturated M A ∧ A.Nonempty ∧
       ∀ X ⊂ A, balancedSaturated M X → X=∅ := by
  classical
  unfold saturatedAtomSets
  constructor
  · intro h
    obtain ⟨B,hB,e⟩ := Finset.mem_map.mp h
    change B.val=A at e
    subst A
    exact ⟨B.2,saturated_atom_min M (mem_intervalAtoms.mp hB).1⟩
  · rintro ⟨hA,hAn,hAm⟩
    exact Finset.mem_map.mpr ⟨⟨A,hA⟩,mem_intervalAtoms.mpr ⟨
      saturated_covBy_of_min M hAn hAm,le_top⟩,rfl⟩

theorem saturatedAtomSets_pairwiseDisjoint : ((saturatedAtomSets M) : Set (Set E)).PairwiseDisjoint id := by
  intro A hA B hB hn'
  obtain ⟨a,_,am⟩ := (mem_saturatedAtomSets_iff M A).mp hA
  obtain ⟨b,_,bm⟩ := (mem_saturatedAtomSets_iff M B).mp hB
  exact balancedSaturated_atomic_disjoint M hn.out a b am bm hn'

theorem saturatedMobius_top_eq_atomSets :
    saturatedMobius M (⊥ : Saturated M) ⊤ =
      if (⋃ B ∈ saturatedAtomSets M,B)=M.E then (-1:ℤ)^(saturatedAtomSets M).card else 0 := by
  classical
  have E' : (⋃ B ∈ saturatedAtomSets M,B) =
      ⋃ B ∈ intervalAtoms (⊥ : Saturated M) ⊤, (B : Set E) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨B,hB,hx⟩
      obtain ⟨A,hA,e⟩ := Finset.mem_map.mp hB
      change A.val=B at e
      exact ⟨A,hA,e.symm ▸ hx⟩
    · rintro ⟨A,hA,hx⟩
      exact ⟨A.val,Finset.mem_map.mpr ⟨A,hA,rfl⟩,hx⟩
  rw [E']
  have T := balanced_crosscut_top M
  simpa only [saturatedMobius,saturatedAtomSets,Finset.card_map] using T


noncomputable def saturatedMobiusFull : ℤ := saturatedMobius M (⊥ : Saturated M) ⊤

theorem saturatedMobiusFull_eq_atomSets :
    saturatedMobiusFull M =
      if (⋃ B ∈ saturatedAtomSets M,B)=M.E then (-1:ℤ)^(saturatedAtomSets M).card else 0 :=
  saturatedMobius_top_eq_atomSets M

theorem saturatedMobius_upper (A : Saturated M) :
    (∑ B ∈ Finset.univ.filter (A ≤ ·),saturatedMobius M B ⊤) =
      if A.val = M.E then 1 else 0 := by
  classical
  change _ = if A.val = (⊤ : Saturated M).val then 1 else 0
  simpa only [saturatedMobius,Subtype.ext_iff] using crosscut_upper A (⊤ : Saturated M)


omit hb in
theorem balanced_contract_inequality (F : Saturated M) :
    ∀ Y⊆(M ／ F.val).E,zCard Y≤2*zRank (M ／ F.val) Y := by
  intro Y hY
  rw [contract_ground] at hY
  have hYE := hY.trans sdiff_subset
  have H := hn.out (Y∪F.val) (union_subset hYE F.2.1)
  have D : Disjoint Y F.val := disjoint_sdiff_left.mono_left hY
  rw [zCard_union D,F.2.2,←zRank_contract_add M F.2.1 hY] at H
  omega

omit hn in
theorem balanced_contract_ground (F : Saturated M) :
    balancedSaturated (M ／ F.val) (M ／ F.val).E := by
  rw [contract_ground]
  exact (balancedSaturated_contract_iff M F.2 Subset.rfl F.2.1).mp hb.out

def saturatedContractIso (F : Saturated M) :
    {X : Saturated M // F ≤ X} ≃o Saturated (M ／ F.val) where
  toFun X := ⟨X.val.val\F.val,
    (balancedSaturated_contract_iff M F.2 X.val.2.1 X.2).mp X.val.2⟩
  invFun Y := by
    have H := Y.2.1
    rw [contract_ground] at H
    have U : (Y.val∪F.val)\F.val=Y.val := by
      ext x
      have hy (hx : x∈Y.val) : x∉F.val := (H hx).2
      simp only [mem_sdiff,mem_union]
      tauto
    have K := (balancedSaturated_contract_iff M F.2 (union_subset (H.trans sdiff_subset) F.2.1)
      subset_union_right).mpr (U.symm ▸ Y.2)
    exact ⟨⟨Y.val∪F.val,K⟩,subset_union_right⟩
  left_inv X := by
    apply Subtype.ext
    apply Subtype.ext
    change X.val.val\F.val∪F.val=X.val.val
    exact sdiff_union_of_subset X.2
  right_inv Y := by
    apply Subtype.ext
    change (Y.val∪F.val)\F.val=Y.val
    have H := Y.2.1
    rw [contract_ground] at H
    ext x
    have hy (hx : x∈Y.val) : x∉F.val := (H hx).2
    simp only [mem_sdiff,mem_union]
    tauto
  map_rel_iff' {X Y} := by
    change X.val.val\F.val⊆Y.val.val\F.val ↔ X.val.val⊆Y.val.val
    constructor
    · intro H x hx
      by_cases h : x∈F.val
      · exact Y.2 h
      · exact (H ⟨hx,h⟩).1
    · intro H
      exact sdiff_subset_sdiff_left H

theorem saturatedMobius_contract (F : Saturated M) :
    letI : Fact (∀ Y⊆(M ／ F.val).E,zCard Y≤2*zRank (M ／ F.val) Y) :=
      ⟨balanced_contract_inequality M F⟩
    letI : Fact (balancedSaturated (M ／ F.val) (M ／ F.val).E) :=
      ⟨balanced_contract_ground M F⟩
    saturatedMobius M F ⊤ = saturatedMobiusFull (M ／ F.val) := by
  classical
  let : Fact (∀ Y⊆(M ／ F.val).E,zCard Y≤2*zRank (M ／ F.val) Y) := ⟨balanced_contract_inequality M F⟩
  let : Fact (balancedSaturated (M ／ F.val) (M ／ F.val).E) := ⟨balanced_contract_ground M F⟩
  have H := crosscut_upper_interval_transport F (⊤ : Saturated M) le_top (saturatedContractIso M F)
  have a : saturatedContractIso M F ⟨F,le_rfl⟩ = (⊥ : Saturated (M ／ F.val)) := by
    apply Subtype.ext
    change F.val\F.val=∅
    exact Set.sdiff_self
  have b : saturatedContractIso M F ⟨⊤,le_top⟩ = (⊤ : Saturated (M ／ F.val)) := by
    apply Subtype.ext
    change M.E\F.val=(M ／ F.val).E
    exact (contract_ground (M := M) (C := F.val)).symm
  rw [a,b] at H
  exact H


end
theorem balanced_clean (M : Matroid E) (hb : balancedSaturated M M.E)
    (hn : ∀ X ⊆ M.E,zCard X ≤ 2*zRank M X) : cleanGround M := by
  intro e he
  constructor
  · by_contra h
    have H := hn {e} (singleton_subset_iff.mpr he)
    have hL : M.IsLoop e := Classical.not_not.mp ((not_isLoop_iff he).not.mpr h)
    simp [zRank,zCard,hL.eRk_eq] at H
  · intro h
    let X := M.E \ {e}
    have hX : X⊆M.E := sdiff_subset
    have hnot : e∉X := by simp [X]
    have hU : insert e X=M.E := by
      ext x
      simp only [X, mem_insert_iff, mem_sdiff,mem_singleton_iff]
      exact ⟨fun h=>h.elim (fun h=>h.symm ▸ he) And.left,
        fun h=> if eq : x=e then Or.inl eq else Or.inr ⟨h,eq⟩⟩
    have hR := eRk_insert_eq_add_one (M:=M) (X:=X)
      (show e∈M.E\M.closure X from ⟨he,h.notMem_closure_of_notMem hnot⟩)
    rw [hU] at hR
    have hRi : zRank M M.E = zRank M X + 1 := by
      unfold zRank
      rw [hR,ENat.toNat_add (finite_eRk M X) (by simp)]
      push_cast
      rfl
    have hC : zCard M.E = zCard X+1 := by
      have h := Set.ncard_insert_of_notMem hnot
      rw [hU] at h
      unfold zCard
      exact_mod_cast h
    have H := hn X hX
    have := hb.2
    omega

theorem balanced_saturated_rankSplit (M : Matroid E) (hb : balancedSaturated M M.E)
    {A B : Set E} (hA : balancedSaturated M A) (hB : balancedSaturated M B)
    (hAn : A.Nonempty) (hBn : B.Nonempty) (hd : Disjoint A B) (hU : A∪B=M.E) :
    RankSplit (zRank M) M.E A B := by
  refine ⟨hAn,hBn,hd,hU,?_⟩
  have H := zCard_union hd
  rw [hU,hb.2,hA.2,hB.2] at H
  omega

omit [Finite E] in
theorem balanced_restrict_inequality (M : Matroid E) {X : Set E} (hX : X⊆M.E)
    (hn : ∀ Y ⊆ M.E,zCard Y ≤ 2*zRank M Y) :
    ∀ Y ⊆ (M ↾ X).E, zCard Y ≤ 2*zRank (M ↾ X) Y := by
  intro Y hY
  rw [restrict_ground_eq] at hY
  simpa only [zRank,restrict_eRk_eq _ hY] using hn Y (hY.trans hX)

omit [Finite E] in
theorem balanced_restrict_ground (M : Matroid E) {X : Set E} (hX : balancedSaturated M X) :
    balancedSaturated (M ↾ X) (M ↾ X).E := by
  refine ⟨Subset.rfl,?_⟩
  rw [restrict_ground_eq]
  simpa only [zRank,restrict_eRk_eq _ Subset.rfl] using hX.2

theorem balanced_atom_connected (M : Matroid E) (hn : ∀ X ⊆ M.E,zCard X ≤ 2*zRank M X)
    {A : Set E} (hA : balancedSaturated M A)
    (hm : ∀ X ⊂ A, balancedSaturated M X → X=∅) :
    CircuitConnected (M ↾ A) := by
  apply (rankConnected_iff_circuitConnected (M ↾ A)).mp
  intro X Y hS
  have U : X ∪ Y = A := hS.2.2.2.1
  have hX : X⊆A := U ▸ subset_union_left
  have hY : Y⊆A := U ▸ subset_union_right
  have h₁ := hn X (hX.trans hA.1)
  have h₂ := hn Y (hY.trans hA.1)
  have cardEq := zCard_union hS.2.2.1
  rw [U,hA.2] at cardEq
  have rEq (Z : Set E) (hZ : Z⊆A) : zRank (M ↾ A) Z = zRank M Z := by
    simp only [zRank,restrict_eRk_eq _ hZ]
  have R : zRank (M ↾ A) X + zRank (M ↾ A) Y = zRank (M ↾ A) A := hS.2.2.2.2
  rw [rEq X hX,rEq Y hY,rEq A Subset.rfl] at R
  have hstrict : X ⊂ A := by
    refine hX.ssubset_of_ne ?_
    intro eq
    obtain ⟨y,hy⟩ := hS.2.1
    have H : y ∈ X := by rw [eq]; exact hY hy
    exact Set.disjoint_left.mp hS.2.2.1 H hy
  exact hS.1.ne_empty (hm X hstrict ⟨hX.trans hA.1,by omega⟩)


#print axioms saturated_atoms_cover_irredundant
#print axioms balanced_clean
#print axioms balanced_crosscut_top
#print axioms balanced_atom_connected
#print axioms saturatedMobius_top_eq_atomSets
#print axioms saturatedMobius_contract
end KiwiLean.Speyer.Structure.Cells
