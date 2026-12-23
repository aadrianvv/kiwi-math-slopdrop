import KiwiLean.S0047.SmallCharLift
import KiwiLean.S0047.RowMultiplicity
namespace KiwiLean.S0047
open OAI.Saxl
noncomputable section

theorem ranks_of_exact_pair {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (F : RowEvaluator) (hx : ∀ g : Equiv.Perm (Fin n), (F α.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) =
      (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (F μ.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) =
      (spechtRep t).character g)
    (hp : quickRowNumerator n F α.rowLens μ.rowLens true = 2 * n.factorial)
    (hm : quickRowNumerator n F α.rowLens μ.rowLens false = 0) :
    signedMultiplicity a t true = 1 ∧ signedMultiplicity a t false = 0 ∧ kronecker a a t = 1 := by
  have p := rowNumerator_eq_signedMultiplicity a t true F hx hy
  have m := rowNumerator_eq_signedMultiplicity a t false F hx hy
  rw [←quickRowNumerator_eq,hp] at p
  rw [←quickRowNumerator_eq,hm] at m
  have he : (2 * n.factorial : ℤ) ≠ 0 := by positivity
  have pp : (signedMultiplicity a t true : ℤ) = 1 := mul_left_cancel₀ he (by simpa using p.symm)
  have mm : (signedMultiplicity a t false : ℤ) = 0 := (mul_eq_zero.mp m.symm).resolve_left he
  have ep : signedMultiplicity a t true = 1 := by exact_mod_cast pp
  have em : signedMultiplicity a t false = 0 := by exact_mod_cast mm
  exact ⟨ep,em,by rw [←signedMultiplicity_sum,ep,em,Nat.add_zero]⟩

set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
theorem rectangle_eight_ordinary {α μ : YoungDiagram} (a : Tableau 8 α) (t : Tableau 8 μ)
    (ha : α.rowLens = [4,4]) (ht : μ.rowLens = [4,4]) :
    signedMultiplicity a t true = 1 ∧ signedMultiplicity a t false = 0 ∧ kronecker a a t = 1 := by
  apply ranks_of_exact_pair a t tenChar ((smallChar_correct 0).genuine (by decide) a)
    ((smallChar_correct 0).genuine (by decide) t) <;> rw [ha,ht] <;> decide
#print axioms rectangle_eight_ordinary
end
end KiwiLean.S0047
