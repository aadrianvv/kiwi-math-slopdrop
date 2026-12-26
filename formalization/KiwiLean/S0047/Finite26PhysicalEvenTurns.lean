import KiwiLean.S0047.Finite26PhysicalSuffix

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

private theorem even_good_eq (L : List NativeSuffix.Entry) (v : List ℕ) (p : Bool) :
    PhysicalList.listGood 26 NativeChars.directEndpoint NativeWeights.U (L.map convert) v p =
    NativeSuffix.listGood 26 NativeChars.directEndpoint NativeWeights.U L v p := by
  simp only [PhysicalList.listGood,NativeSuffix.listGood,List.map_map]
  rfl

private theorem even_check_eq (L : List NativeSuffix.Entry) (v : List ℕ) :
    PhysicalList.listCheck 26 directEndpoint NativeWeights.U (L.map convert) NativeSuffix.limit v =
    NativeSuffix.listCheck 26 NativeChars.directEndpoint NativeWeights.U L NativeSuffix.limit v := by
  rw [←Compact.direct_agrees]
  simp only [PhysicalList.listCheck,NativeSuffix.listCheck,←List.map_take,even_good_eq]
  rfl

/-- The selected class has positive permutation sign. Fixed points do not change this sign. -/
def plusClass (e : PhysicalList.Entry) : Bool := decide ((-1 : ℤ)^(e.cls.sum+e.cls.card) = 1)

private theorem even_start : (book.take 7).all plusClass = true := by decide +kernel

/-- The original middle-height target gate in the existing 2,149-row suffix. -/
def inSuffix (μ : YoungDiagram) : Prop :=
  ExteriorRequired μ ∧ 6 < μ.colLen 0 ∧ μ.colLen 0 < 23 ∧
  μ.rowLen 0 < max 2 (μ.rowLen 1)+4 ∧ μ.rowLens ∈ (NativeWeights.quickPartitionRows 26 26).drop 287

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem suffix_even_transpose (a : Tableau 26 (finiteSource 16)) {μ : YoungDiagram}
    (t : Tableau 26 μ) (gate : inSuffix μ) (hk : NativeSuffix.limit μ.rowLens ≤ 7)
    (b : Tableau 26 μ.transpose) :
    0 < signedMultiplicity a b true ∧ 0 < signedMultiplicity a b false := by
  obtain ⟨hr,h7,h23,hgap,mem⟩ := gate
  have ok : NativeSuffix.targetFor NativeChars.directEndpoint μ.rowLens = true :=
    List.all_eq_true.mp NativeSuffix.all_tr μ.rowLens mem
  unfold NativeSuffix.targetFor NativeSuffix.sixOffCheck at ok
  have off : ¬ (μ.rowLens.length ≤ 6 ∨ 26 ≤ μ.rowLens.length+3 ∨
      max 2 (NativeChars.readRow μ.rowLens 1)+4 ≤ NativeChars.readRow μ.rowLens 0) := by
    change ¬ (μ.rowLens.length ≤ 6 ∨ 26 ≤ μ.rowLens.length+3 ∨
      max 2 (readRow μ.rowLens 1)+4 ≤ readRow μ.rowLens 0)
    simp only [length_rowLens,readRow_rowLens]
    omega
  rw [ite_eq_right off] at ok
  let k := NativeSuffix.limit μ.rowLens
  let L := book.take k
  let C := (L.map PhysicalList.Entry.cls).toFinset
  let Y := shortTarget 26 directEndpoint μ.rowLens
  let Z := fun u : Multiset ℕ => (-1:ℤ)^(u.sum+u.card) * Y u
  have Ck : PhysicalList.Checked 26 NativeWeights.X L := checked_brief (by dsimp only [k]; omega)
  have readB : PhysicalList.listCheck 26 directEndpoint NativeWeights.U book NativeSuffix.limit μ.rowLens = true :=
    (even_check_eq NativeSuffix.entries μ.rowLens).trans ok
  have need : rowNeedsBoth μ.rowLens = true := by
    simpa only [rowNeedsBoth,length_rowLens,readRow_rowLens,decide_eq_true_eq,ExteriorRequired] using hr
  simp only [PhysicalList.listCheck,need,Bool.not_true,Bool.false_or,Bool.and_eq_true] at readB
  have matchOn (u : Multiset ℕ) (hu : u ∈ C) : Z u = Y u := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have hyes := List.all_eq_true.mp even_start e ((List.take_sublist_take_left hk).subset he)
    have hp : (-1:ℤ)^(e.cls.sum+e.cls.card) = 1 := of_decide_eq_true hyes
    simp only [Z,hp,one_mul]
  have genuine (g : Equiv.Perm (Fin 26)) : (Z g.cycleType : ℂ) = (spechtRep b).character g := by
    have sg : (((-1:ℤ)^(g.cycleType.sum+g.cycleType.card) : ℤ) : ℂ) = signC g := by
      rw [signC_def,Equiv.Perm.sign_of_cycleType]
      simp
    have chr : (Y g.cycleType : ℂ) = (spechtRep t).character g :=
      shortTarget_genuine t le_rfl directEndpoint (directEndpoint_correct 26) g
    simp only [Z,Int.cast_mul,sg,chr,char_specht_transpose t g,←mul_assoc,signC_mul_self,one_mul]
    exact congrFun (specht_char_shape rfl (transposeTableau t) b) g
  have signed (p : Bool) (hc : PhysicalList.listGood 26 directEndpoint NativeWeights.U L μ.rowLens p = true) :
      0 < signedMultiplicity a b p := by
    have hc' : prefixGood 26 NativeWeights.X Y NativeWeights.U C p = true :=
      (PhysicalList.list_good Ck directEndpoint NativeWeights.U μ.rowLens p).trans hc
    have cor : correlation C (classSize 26) (twiceSignedRow p NativeWeights.X) Z =
        correlation C (classSize 26) (twiceSignedRow p NativeWeights.X) Y := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [matchOn u hu]
    have en : energy C (classSize 26) Z = energy C (classSize 26) Y := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [matchOn u hu]
    have H := of_decide_eq_true hc'
    apply signedMultiplicity_pos_of_class_certificate a b p NativeWeights.X Z
      (SourceTrace.full_source_row a) genuine C _ (cor.symm ▸ H.1)
    · simpa only [←quickClassCatalogue_eq,SourceTrace.energy_checked,cor,en] using H.2
    · intro u hu
      rw [←quickClassCatalogue_eq]
      exact PhysicalList.checked_order Ck u (List.mem_toFinset.mp hu)
  exact ⟨signed true readB.1,signed false readB.2⟩

/-- The same fixed source works on the union of the original suffix and its
transpose wherever the qualifying certificate reads only the first seven even classes. -/
theorem suffix_with_even_turns (a : Tableau 26 (finiteSource 16)) {μ : YoungDiagram}
    (t : Tableau 26 μ)
    (gate : inSuffix μ ∨ (inSuffix μ.transpose ∧ NativeSuffix.limit μ.transpose.rowLens ≤ 7)) :
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false := by
  rcases gate with h | ⟨h,hk⟩
  · obtain ⟨hr,h7,h23,hgap,mem⟩ := h
    exact suffix_actual a t hr h7 h23 hgap mem
  · let P : YoungDiagram → Prop := fun ν => ∀ b : Tableau 26 ν,
      0 < signedMultiplicity a b true ∧ 0 < signedMultiplicity a b false
    have H0 : P μ.transpose.transpose := suffix_even_transpose a (transposeTableau t) h hk
    have H1 : P μ := (congrArg P (YoungDiagram.transpose_transpose μ)).mp H0
    exact H1 t

#print axioms suffix_even_transpose
#print axioms suffix_with_even_turns

end
end KiwiLean.S0047.FiniteAtlas26.Physical
