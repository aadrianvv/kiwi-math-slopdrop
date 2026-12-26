import KiwiLean.S0047.FiniteIndependentRows
import KiwiLean.S0047.FiniteThirdFloor

/-! A choice of three independent corners admitting a nonsymmetric
deletion gives a good coefficient in the three-letter test. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram
noncomputable section

def rowTriples (v : List ℕ) :=
  ((rowDrops v).powersetCard 3).filter (fun R => ∃ i ∈ R, readRow v i-1 ∉ R)

variable {n : ℕ} {α : YoungDiagram} {R : Finset ℕ}

lemma delete_asym (ha : α.transpose = α) (h : R ⊆ rowDrops α.rowLens)
    (off : ∃ i ∈ R, readRow α.rowLens i-1 ∉ R) :
    (deleteEnds h).transpose ≠ deleteEnds h := by
  intro eq
  obtain ⟨i,hi,miss⟩ := off
  rw [readRow_rowLens] at miss
  obtain ⟨inA,notB⟩ := (deleted_iff h (rowEnd α i)).mpr (mem_image_of_mem _ hi)
  have ex : (rowEnd α i).swap ∈ α := mem_transpose.mp (by rwa [ha])
  have no : (rowEnd α i).swap ∉ deleteEnds h := by rwa [←mem_transpose,eq]
  obtain ⟨j,hj,E⟩ := mem_image.mp ((deleted_iff h _).mp ⟨ex,no⟩)
  have e : j = α.rowLen i-1 := congrArg Prod.fst E
  exact miss (e ▸ hj)

lemma three_paths {p : Nat.Partition (n+3)} {b : Nat.Partition n}
    (h : R ⊆ rowDrops (partitionDiagram p).rowLens) (count : R.card = 3)
    (E : partitionDiagram b = deleteEnds h) :
    3 ≤ (thirdPaths p b).card := by
  classical
  have pick (T : Finset ℕ) (ht : T ∈ R.powersetCard 2) :
      ∃ q ∈ thirdPaths p b, ∃ d : T ⊆ rowDrops (partitionDiagram p).rowLens, partitionDiagram q = deleteEnds d := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    have d := sub.trans h
    have s : (deleteEnds d).card = n+1 := by
      rw [delete_size,sz,show (partitionDiagram p).card = n+3 from card_ofPartition p]
      omega
    let q := (deleteEnds d).toPartition s
    have Q : partitionDiagram q = deleteEnds d := ofPartition_toPartition s
    refine ⟨q,mem_filter.mpr ⟨mem_univ _,?_⟩,d,Q⟩
    rw [Q,E]
    exact ⟨delete_horizontal d,delete_mono sub⟩
  choose! f good eq using pick
  have J : (R.powersetCard 2).card ≤ (thirdPaths p b).card := by
    apply card_le_card_of_injOn f good
    intro x hx y hy K
    obtain ⟨d,X⟩ := eq x hx
    obtain ⟨e,Y⟩ := eq y hy
    rw [K,Y] at X
    exact delete_inj X.symm
  rw [card_powersetCard,count] at J
  exact J

theorem third_family (p : Nat.Partition (n+3)) (ha : (partitionDiagram p).transpose = partitionDiagram p) :
    ∃ S : Finset (Nat.Partition n), S.card = (rowTriples (partitionDiagram p).rowLens).card ∧
      ∀ b ∈ S, ThirdGood p b := by
  classical
  let L := rowTriples (partitionDiagram p).rowLens
  have pick (T : Finset ℕ) (ht : T ∈ L) :
      ∃ b, ThirdGood p b ∧ ∃ d : T ⊆ rowDrops (partitionDiagram p).rowLens, partitionDiagram b = deleteEnds d := by
    obtain ⟨sub,off⟩ := mem_filter.mp ht
    obtain ⟨d,sz⟩ := mem_powersetCard.mp sub
    have s : (deleteEnds d).card = n := by
      rw [delete_size,sz,show (partitionDiagram p).card = n+3 from card_ofPartition p]
      omega
    let b := (deleteEnds d).toPartition s
    have B : partitionDiagram b = deleteEnds d := ofPartition_toPartition s
    refine ⟨b,⟨?_,three_paths d sz B⟩,d,B⟩
    unfold GoodPair
    rw [B]
    exact ⟨delete_horizontal d,delete_vertical ha d,delete_asym ha d off⟩
  choose! f good eq using pick
  have inj : Set.InjOn f (↑L : Set (Finset ℕ)) := by
    intro x hx y hy K
    obtain ⟨d,X⟩ := eq x hx
    obtain ⟨e,Y⟩ := eq y hy
    rw [K,Y] at X
    exact delete_inj X.symm
  refine ⟨L.image f,card_image_of_injOn inj,?_⟩
  intro b hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  exact good z hz

#print axioms third_family
end
end KiwiLean.S0047.CriticalHook
