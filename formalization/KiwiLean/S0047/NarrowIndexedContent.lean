import KiwiLean.S0047.NarrowProjectedTabloid
import OAI.RepresentationTheory.Saxl.YoungRule
/-! The physical quotient tabloid uses reversed staircase row letters, so code c has c+1 copies. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl Finset

def countWord {P : Type*} [Fintype P] {d : ℕ} (w : P→Fin d) (c : Fin d) : ℕ := (univ.filter (fun p=>w p=c)).card
lemma countWord_sum {P : Type*} [Fintype P] {d : ℕ} (w : P→Fin d) (c : Fin d) : countWord w c=∑ p,if w p=c then 1 else 0 := Finset.card_filter _ _
lemma countWord_perm {n d : ℕ} (w : Fin n→Fin d) (g : Equiv.Perm (Fin n)) (c) : countWord (w ∘ g) c=countWord w c := by
  rw [countWord_sum,countWord_sum]; exact Equiv.sum_comp g (fun i=>if w i=c then (1:ℕ) else 0)
lemma wordOrbit_counts {n d : ℕ} (v w : Fin n→Fin d) : wordOrbit v w ↔ ∀ c,countWord w c=countWord v c := by
  constructor
  · rintro ⟨g,rfl⟩ c; exact countWord_perm v g c
  · intro H; obtain ⟨g,hg⟩ := perm_of_equal_content w v H; exact ⟨g,hg.symm⟩
lemma physical_letter_count (m : ℕ) (c : Fin ((staircase m).colLen 0)) : countWord (repeatedTarget m) c=c.val+1 := by
  have E (i) : repeatedTarget m i=c ↔ rowWord (stairTableau m) i=Fin.rev c := by constructor <;> intro H <;> simpa [repeatedTarget] using congrArg Fin.rev H
  unfold countWord; simp_rw [E]; rw [rowWord_content,staircase_rowLen,Fin.val_rev]
  have len:(staircase m).colLen 0=m:=by simp [staircase_colLen]
  have :=c.isLt;omega
lemma orbit_iff_physical_count {m : ℕ} (w) : wordOrbit (repeatedTarget m) w ↔ ∀ c,countWord w c=c.val+1 := by
  rw [wordOrbit_counts]; simp only [physical_letter_count]
lemma physical_color_rev (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) (i) : (orbitColorWord m g i).val+(color m g i).val+1=m := by
  have H := (color m g i).isLt
  change (Fin.rev (rowWord (stairTableau m) (g.symm i))).val+(color m g i).val+1=m
  rw [Fin.val_rev]
  have len:(staircase m).colLen 0=m:=by simp [staircase_colLen]
  change (staircase m).colLen 0-(((stairTableau m) (g.symm i)).val.1+1)+((stairTableau m) (g.symm i)).val.1+1=m
  dsimp only [color] at H; omega
#print axioms orbit_iff_physical_count
#print axioms physical_color_rev
end
end KiwiLean.S0047.Slonim
