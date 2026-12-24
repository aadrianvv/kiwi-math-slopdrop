import KiwiLean.S0047.BalancedArmSeedChecks
import KiwiLean.S0047.BalancedArmCharacterReflection

/-! Eight odd residual masks, the empty mask and four column-pair seeds are
the only finite character calculations behind the balanced two-row packet. -/
namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl
noncomputable section

theorem reflected {a b c d:ℕ} (hn:size a b c d≤10) (ok:shortCheck a b c d=true) : Good a b c d :=by
  let n:=size a b c d
  let A:=canonicalTableau (balance n) (balance_card n)
  let T:=canonicalTableau (four a b c d) (four_card a b c d)
  apply SomeSign.of_ordinary A T
  apply ordinary_of_small_quick A T hn
  simp only [balance,four_rows]
  change decide (0<quickRowNumerator n tenChar (rows (n%2) (n/2) 0 0) (rows a b c d) true+
            quickRowNumerator n tenChar (rows (n%2) (n/2) 0 0) (rows a b c d) false)=true at ok
  exact of_decide_eq_true ok

theorem tiny_mask_good (a b c d:Fin 2) (h:size a b c d%2=1∨size a b c d=0):Good a b c d :=
  reflected (by dsimp [size];have:=a.isLt;have:=b.isLt;have:=c.isLt;have:=d.isLt;omega) (tiny_masks a b c d h)

theorem pair_one : Good 2 0 0 0 := reflected (by decide) small_pair_one
theorem pair_two : Good 0 2 0 0 := reflected (by decide) small_pair_two
theorem pair_three : Good 0 0 2 0 := reflected (by decide) small_pair_three
theorem pair_four : Good 0 0 0 2 := reflected (by decide) small_pair_four
#print axioms tiny_masks
#print axioms reflected
end
end KiwiLean.S0047.Shape.ArmPacket
