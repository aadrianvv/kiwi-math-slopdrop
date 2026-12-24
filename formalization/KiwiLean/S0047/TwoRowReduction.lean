import KiwiLean.S0047.TwoRowRectanglePacking
/-! Reduction of every nonexceptional two-row boundary, without any further
nonuniform assumptions, to four actual small physical square coefficients. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl

theorem two_row_split_of_four_seeds
    (d₃ : Both (staircase 4) (twoRow 10 3)) (d₅ : Both (staircase 4) (twoRow 10 5))
    (z₂ : SomeSign (rect 2 4) (twoRow 8 4)) (z₃ : SomeSign (rect 3 4) (twoRow 12 6))
    (m j : ℕ) (hm : 8≤m) (hj : 3≤j) (ht : 2*j≤(staircase m).card) :
    Both (staircase m) (twoRow (staircase m).card j) := by
  let h := m-4
  have he : h+4=m := by dsimp [h]; omega
  have hd : (staircase 4).card=10 := by rw [staircase_card]
  have hc : 10+(residual h).card=(staircase m).card := by
    rw [←hd,←vAdd_card,residual_reconstruct,he]
  have hR : 16 ≤ (residual h).card := by rw [residual_card]; omega
  let s := if j<5 then 3 else 5
  have hB : Both (staircase 4) (twoRow 10 s) := by unfold s; split <;> assumption
  have hs : 2*s≤10 := by dsimp [s]; split <;> omega
  have hsj : s≤j := by dsimp [s]; split <;> omega
  have hfit : 2*(j-s)≤(residual h).card := by dsimp [s]; split <;> omega
  have H := hB.vertical (residual_some_sign z₂ z₃ h (j-s) (by omega) hfit)
  rwa [residual_reconstruct,he,twoRow_hAdd hs hfit,hc,Nat.add_sub_of_le hsj] at H

/-- Manuscript's geometric two-row formulation; the target and the supplied
physical multiplicities are independent of tableau choices. -/
theorem every_two_row_split_of_four_seeds
    (d₃ : Both (staircase 4) (twoRow 10 3)) (d₅ : Both (staircase 4) (twoRow 10 5))
    (z₂ : SomeSign (rect 2 4) (twoRow 8 4)) (z₃ : SomeSign (rect 3 4) (twoRow 12 6))
    (m : ℕ) (hm : 8≤m) {μ : YoungDiagram} (t : Tableau (staircase m).card μ)
    (h₂ : μ.colLen 0≤2) (hj : 3≤μ.rowLen 1) (a : Tableau (staircase m).card (staircase m)) :
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false := by
  have hμ : μ.card = (staircase m).card := by simpa using (Fintype.card_congr t).symm
  have ht := rowPrefix_eq_card μ h₂
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at ht
  have H := μ.rowLen_anti 0 1 (by decide)
  have he : μ = twoRow (staircase m).card (μ.rowLen 1) := (twoRow_shape h₂).trans (congrArg (fun n => twoRow n (μ.rowLen 1)) hμ)
  have z := two_row_split_of_four_seeds d₃ d₅ z₂ z₃ m (μ.rowLen 1) hm hj (by omega)
  rw [←he] at z
  exact ⟨(z true).2 _ a t,(z false).2 _ a t⟩

#print axioms every_two_row_split_of_four_seeds
end
end KiwiLean.S0047.Shape
