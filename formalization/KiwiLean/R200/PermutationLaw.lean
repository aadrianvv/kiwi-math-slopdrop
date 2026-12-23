import KiwiLean.R200.Draw
import KiwiLean.R200.Pushforward

namespace KiwiLean.R200

open KiwiLean.R209

noncomputable def drawPermutation {p : ℕ} [Fact p.Prime] (d : Draw p) :
    Equiv.Perm (Fin (Fintype.card (Letter (ZMod p)))) :=
  keyPermutation (Fintype.equivFin (Letter (ZMod p))) (drawKey d) (drawKey_injective d)

noncomputable def drawLaw (p : ℕ) [Fact p.Prime] :
    FinLaw (Equiv.Perm (Fin (Fintype.card (Letter (ZMod p))))) :=
  mapLaw (uniformLaw (Draw p)) drawPermutation

theorem commonOrderLength_drawPermutation {p : ℕ} [Fact p.Prime] (d e : Draw p) :
    commonOrderLength (drawPermutation d) (drawPermutation e) = drawLCS d e := by
  exact (commonOrderLength_keyPermutation (Fintype.equivFin (Letter (ZMod p)))
    (drawKey d) (drawKey e) (drawKey_injective d) (drawKey_injective e)).symm

theorem pairExpectation_drawLaw {p : ℕ} [Fact p.Prime] :
    pairExpectation (drawLaw p) (fun a b => (commonOrderLength a b : ℝ)) =
      uniformAvg (fun x : Draw p × Draw p => (drawLCS x.1 x.2 : ℝ)) := by
  unfold drawLaw
  rw [pairExpectation_mapLaw, pairExpectation_uniformLaw]
  apply uniformAvg_congr
  intro x
  exact congrArg (fun n : ℕ => (n : ℝ)) (commonOrderLength_drawPermutation x.1 x.2)

theorem pairExpectation_drawLaw_le {p : ℕ} [Fact p.Prime] :
    pairExpectation (drawLaw p) (fun a b => (commonOrderLength a b : ℝ)) ≤ 68 * (p : ℝ) := by
  rw [pairExpectation_drawLaw]
  exact uniformDrawPairLCS_le

theorem card_letter {p : ℕ} [Fact p.Prime] : Fintype.card (Letter (ZMod p)) = p ^ 3 := by
  change Fintype.card (ZMod p × ZMod p × ZMod p) = p ^ 3
  simp only [Fintype.card_prod, ZMod.card]
  ring

theorem cubeRoot_card_letter {p : ℕ} [Fact p.Prime] :
    (Fintype.card (Letter (ZMod p)) : ℝ) ^ (1 / 3 : ℝ) = (p : ℝ) := by
  rw [card_letter]
  push_cast
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by positivity)]
  norm_num

theorem le_pairExpectation_drawLaw {p : ℕ} [Fact p.Prime] :
    (p : ℝ) ≤ pairExpectation (drawLaw p) (fun a b => (commonOrderLength a b : ℝ)) := by
  rw [← cubeRoot_card_letter]
  exact cubeRoot_card_le_pairExpectation (drawLaw p)

theorem pairExpectation_drawLaw_bounds {p : ℕ} [Fact p.Prime] :
    (Fintype.card (Letter (ZMod p)) : ℝ) ^ (1 / 3 : ℝ) ≤
        pairExpectation (drawLaw p) (fun a b => (commonOrderLength a b : ℝ)) ∧
      pairExpectation (drawLaw p) (fun a b => (commonOrderLength a b : ℝ)) ≤
        68 * (Fintype.card (Letter (ZMod p)) : ℝ) ^ (1 / 3 : ℝ) := by
  rw [cubeRoot_card_letter]
  exact ⟨le_pairExpectation_drawLaw, pairExpectation_drawLaw_le⟩

end KiwiLean.R200
