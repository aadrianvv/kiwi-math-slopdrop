module

public import KiwiLean.SpeyerP2bcSupport.P2cRankSixElevenReduction
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type}

def mask11 (m : ℕ) : Finset (Fin 11) := Finset.univ.filter fun i=> m.testBit i.val

def selected11 (f : Fin 11→E) (m : ℕ) : Set E := f '' (↑(mask11 m) : Set (Fin 11))

theorem selected11_ncard (f : Fin 11↪E) (m : ℕ) :
    (selected11 f m).ncard=(mask11 m).card := by
  rw [selected11,Set.ncard_image_of_injective _ f.injective,Set.ncard_coe_finset]

theorem selected11_subset (f : Fin 11→E) {m n : ℕ} (h : mask11 m⊆mask11 n) :
    selected11 f m⊆selected11 f n := image_mono h

theorem selected11_union (f : Fin 11→E) {m n k : ℕ} (h : mask11 m ∪ mask11 n=mask11 k) :
    selected11 f m∪selected11 f n=selected11 f k := by
  unfold selected11
  rw [←Set.image_union,←Finset.coe_union,h]

theorem selected11_inter (f : Fin 11↪E) {m n k : ℕ} (h : mask11 m ∩ mask11 n=mask11 k) :
    selected11 f m∩selected11 f n=selected11 f k := by
  unfold selected11
  rw [← Set.image_inter f.injective,←Finset.coe_inter,h]

theorem selected11_sdiff (f : Fin 11↪E) {m n k : ℕ} (h : mask11 m \ mask11 n=mask11 k) :
    selected11 f m\selected11 f n=selected11 f k := by
  unfold selected11
  rw [← Set.image_sdiff f.injective,←Finset.coe_sdiff,h]

structure NormalizedEleven (M : Matroid E) (P : ElevenCircuitPattern M) where
  numbering : Fin 11↪E
  numberedC : selected11 numbering 31=P.C
  numberedA : selected11 numbering 224=P.A
  numberedB : selected11 numbering 1792=P.B
  firstShort : M.IsCircuit (selected11 numbering 99)
  firstLong : M.IsCircuit (selected11 numbering 124)

set_option maxHeartbeats 1500000 in
theorem normalized_eleven_exists [Fintype E] (M : Matroid E) (P : ElevenCircuitPattern M) :
    Nonempty (NormalizedEleven M P) := by
  obtain ⟨a,b,c,hab,hac,hbc,hA⟩ := Set.ncard_eq_three.mp P.Acard
  obtain ⟨d,e,f,hde,hdf,hef,hB⟩ := Set.ncard_eq_three.mp P.Bcard
  have abA : ({a,b}:Set E)⊆P.A := by rw [hA]; simp [insert_subset_iff]
  obtain ⟨S,hS,hS2,hcirc₁,hcirc₂⟩ := P.pairSplit {a,b} (Or.inl abA) (ncard_pair hab)
  obtain ⟨x,y,hxy,hST⟩ := Set.ncard_eq_two.mp hS2
  have hC3 : (P.C\S).ncard=3 := by
    have H := Set.ncard_sdiff_add_ncard_of_subset hS
    have hc := P.Ccard
    omega
  obtain ⟨z,u,v,hzu,hzv,huv,hT⟩ := Set.ncard_eq_three.mp hC3
  have hC : P.C={x,y,z,u,v} := by
    rw [←sdiff_union_of_subset hS,hT,hST]
    ext i; simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
  let L : List E := [x,y,z,u,v,a,b,c,d,e,f]
  have listBound (i : E) (hi : i∈[x,y,z,u,v]) : i∈P.C := by simpa [hC] using hi
  have listA (i : E) (hi : i∈[a,b,c]) : i∈P.A := by simpa [hA] using hi
  have listB (i : E) (hi : i∈[d,e,f]) : i∈P.B := by simpa [hB] using hi
  have disT : Disjoint S (P.C\S) := disjoint_sdiff_right
  have ndC : ([x,y,z,u,v] : List E).Nodup := by
    change ([x,y]++[z,u,v]).Nodup
    refine List.nodup_append.mpr ⟨by simp [hxy],by simp [hzu,hzv,huv],?_⟩
    intro i hi j hj eq
    have hjT : j∈P.C\S := by simpa [hT] using hj
    exact Set.disjoint_left.mp disT (by simpa [hST] using hi) (eq.symm ▸ hjT)
  have nd : L.Nodup := by
    change (([x,y,z,u,v]++[a,b,c])++[d,e,f]).Nodup
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ndC,by simp [hab,hac,hbc],?_⟩,
      by simp [hde,hdf,hef],?_⟩
    · intro i hi j hj eq
      exact Set.disjoint_left.mp P.CA (listBound i hi) (eq.symm ▸ listA j hj)
    · intro i hi j hj eq
      rcases List.mem_append.mp hi with hi|hi
      · exact Set.disjoint_left.mp P.CB (listBound i hi) (eq.symm ▸ listB j hj)
      · exact Set.disjoint_left.mp P.AB (listA i hi) (eq.symm ▸ listB j hj)
  let F : Fin 11↪E := ⟨L.get,nd.injective_get⟩
  have H0 : F 0=x := rfl
  have H1 : F 1=y := rfl
  have H2 : F 2=z := rfl
  have H3 : F 3=u := rfl
  have H4 : F 4=v := rfl
  have H5 : F 5=a := rfl
  have H6 : F 6=b := rfl
  have H7 : F 7=c := rfl
  have H8 : F 8=d := rfl
  have H9 : F 9=e := rfl
  have H10 : F 10=f := rfl
  have m31 : mask11 31={0,1,2,3,4} := by decide
  have m224 : mask11 224={5,6,7} := by decide
  have m1792 : mask11 1792={8,9,10} := by decide
  have m99 : mask11 99={0,1,5,6} := by decide
  have m124 : mask11 124={2,3,4,5,6} := by decide
  refine ⟨⟨F,?_,?_,?_,?_,?_⟩⟩
  · rw [selected11,m31,hC]
    simp [H0,H1,H2,H3,H4]
  · rw [selected11,m224,hA]
    simp [H5,H6,H7]
  · rw [selected11,m1792,hB]
    simp [H8,H9,H10]
  · rw [selected11,m99]
    rw [hST] at hcirc₁
    convert hcirc₁ using 1
    ext i
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,
      Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union]
    change (i=x ∨ i=y ∨ i=a ∨ i=b) ↔ (i=a ∨ i=b) ∨ (i=x ∨ i=y)
    tauto
  · rw [selected11,m124]
    rw [hT] at hcirc₂
    convert hcirc₂ using 1
    ext i
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,
      Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union]
    change (i=z ∨ i=u ∨ i=v ∨ i=a ∨ i=b) ↔ (i=a ∨ i=b) ∨ (i=z ∨ i=u ∨ i=v)
    tauto

#print axioms normalized_eleven_exists
end KiwiLean.Speyer.Structure.Cells
