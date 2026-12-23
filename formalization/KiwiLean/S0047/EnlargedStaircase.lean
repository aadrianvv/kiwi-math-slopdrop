import KiwiLean.S0047.SignParity
import OAI.RepresentationTheory.Saxl.Basic

/-! The enlarged self-conjugate staircase witness is a literal finite Young diagram.
Its four disjoint arms, extent, column profile, cardinality and Durfee size are explicit. -/
namespace KiwiLean.S0047
open OAI.Saxl
private lemma in_stair (m i j : ℕ) : (i,j) ∈ (staircase m).cells ↔ i+j<m := by
  simp only [staircase,Finset.mem_filter,Finset.mem_product,Finset.mem_range]; omega

private def arm (i lo hi : ℕ) : Finset (ℕ × ℕ) := {i} ×ˢ Finset.Ico lo hi
private def leg (j lo hi : ℕ) : Finset (ℕ × ℕ) := Finset.Ico lo hi ×ˢ {j}
private lemma in_arm {i j a l h : ℕ} : (i,j) ∈ arm a l h ↔ i=a ∧ l ≤ j ∧ j<h := by
  simp only [arm,Finset.mem_product,Finset.mem_singleton,Finset.mem_Ico]
private lemma in_leg {i j a l h : ℕ} : (i,j) ∈ leg a l h ↔ l ≤ i ∧ i<h ∧ j=a := by
  simp only [leg,Finset.mem_product,Finset.mem_Ico,Finset.mem_singleton]; tauto

def enlarged (m b s : ℕ) (hm : 4 ≤ m) (hs : 1 ≤ s) : YoungDiagram where
  cells := (staircase m).cells ∪ arm 0 m (m+b+s-1) ∪ arm 1 (m-1) (m+b-1) ∪
    leg 0 m (m+b+s-1) ∪ leg 1 (m-1) (m+b-1)
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨k,l⟩ ⟨hi,hj⟩ he
    simp only [Finset.mem_coe,Finset.mem_union,in_stair,in_arm,in_leg] at he ⊢
    change k ≤ i at hi; change l ≤ j at hj
    omega

private lemma in_enlarged {m b s i j : ℕ} (hm : 4≤m) (hs : 1≤s) :
    (i,j) ∈ enlarged m b s hm hs ↔
      i + j < m ∨ (i = 0 ∧ m ≤ j ∧ j < m + b + s - 1) ∨ (i = 1 ∧ m - 1 ≤ j ∧ j < m + b - 1) ∨
      (m ≤ i ∧ i < m + b + s - 1 ∧ j = 0) ∨ (m - 1 ≤ i ∧ i < m + b - 1 ∧ j = 1) := by
  change (i,j) ∈ (enlarged m b s hm hs).cells ↔ _
  simp only [enlarged,Finset.mem_union,in_stair,in_arm,in_leg]; tauto

theorem enlarged_self_transpose (m b s) (hm : 4≤m) (hs : 1≤s) :
    (enlarged m b s hm hs).transpose = enlarged m b s hm hs := by
  apply SetLike.ext; rintro ⟨i,j⟩
  rw [YoungDiagram.mem_transpose]
  change ((j,i) ∈ enlarged m b s hm hs) ↔ _
  rw [in_enlarged,in_enlarged]; omega

private lemma arm_card (i l h) : (arm i l h).card = h-l := by simp [arm]
private lemma leg_card (i l h) : (leg i l h).card = h-l := by simp [leg]

theorem enlarged_card (m b s) (hm : 4≤m) (hs : 1≤s) :
    (enlarged m b s hm hs).card = (staircase m).card + 2*(2*b+s-1) := by
  let S := (staircase m).cells
  let A := arm 0 m (m+b+s-1)
  let B := arm 1 (m-1) (m+b-1)
  let C := leg 0 m (m+b+s-1)
  let D := leg 1 (m-1) (m+b-1)
  have hA : Disjoint S A := by
    apply Finset.disjoint_left.mpr; rintro ⟨i,j⟩ ha hb
    simp only [S,A,in_stair,in_arm] at ha hb; omega
  have hB : Disjoint (S∪A) B := by
    apply Finset.disjoint_left.mpr; rintro ⟨i,j⟩ ha hb
    simp only [Finset.mem_union,S,A,B,in_stair,in_arm] at ha hb; omega
  have hC : Disjoint (S∪A∪B) C := by
    apply Finset.disjoint_left.mpr; rintro ⟨i,j⟩ ha hb
    simp only [Finset.mem_union,S,A,B,C,in_stair,in_arm,in_leg] at ha hb; omega
  have hD : Disjoint (S∪A∪B∪C) D := by
    apply Finset.disjoint_left.mpr; rintro ⟨i,j⟩ ha hb
    simp only [Finset.mem_union,S,A,B,C,D,in_stair,in_arm,in_leg] at ha hb; omega
  change (S∪A∪B∪C∪D).card = S.card + _
  rw [Finset.card_union_of_disjoint hD,Finset.card_union_of_disjoint hC,
    Finset.card_union_of_disjoint hB,Finset.card_union_of_disjoint hA]
  simp only [A,B,C,D,arm_card,leg_card]; omega

theorem enlarged_durfee (m b s) (hm : 4≤m) (hs : 1≤s) :
    durfee (enlarged m b s hm hs) = (m+1)/2 := by
  let f (i : ℕ) := (i,i)
  have H : ((enlarged m b s hm hs).cells.filter fun x => x.1=x.2) = (Finset.range ((m+1)/2)).image f := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_range,f,Prod.mk.injEq]
    change (((i,j) ∈ enlarged m b s hm hs) ∧ i=j) ↔ _
    rw [in_enlarged]
    constructor
    · rintro ⟨he,rfl⟩; exact ⟨i,by omega,rfl,rfl⟩
    · rintro ⟨k,hk,rfl,rfl⟩; exact ⟨Or.inl (by omega),rfl⟩
  unfold durfee; rw [H,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),Finset.card_range]

def enlargedHeight (m b s j : ℕ) : ℕ :=
  if j=0 then m+b+s-1 else if j=1 then m+b-1 else if j<m-2 then m-j else
  if j<m-1+b then 2 else if j<m+b+s-1 then 1 else 0

/-- Literal manuscript column list: the two extended columns, heights m−2 down to 3,
b+1 columns of height 2, and s columns of height 1. -/
theorem enlarged_colLen (m b s) (hm : 4≤m) (hs : 1≤s) (j : ℕ) :
    (enlarged m b s hm hs).colLen j = enlargedHeight m b s j := by
  have H (i : ℕ) : i < (enlarged m b s hm hs).colLen j ↔ i < enlargedHeight m b s j := by
    rw [←YoungDiagram.mem_iff_lt_colLen,in_enlarged]
    unfold enlargedHeight
    split_ifs <;> omega
  have h1 := H ((enlarged m b s hm hs).colLen j)
  have h2 := H (enlargedHeight m b s j)
  omega

#print axioms enlarged_self_transpose
#print axioms enlarged_card
#print axioms enlarged_durfee
#print axioms enlarged_colLen
end KiwiLean.S0047
