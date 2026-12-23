import KiwiLean.R404.Dec23GenuineFourOnly
/-! The other side of the *same* literal first failed square length:
the real Russo/Fisher first-failure argument from critical arms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem lower_first_square_from_guard {ε b:ℝ}(bp:0<b)
    (guard:∀(p:Icc (0:ℝ) 1)(t:ℕ),|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b → NoEarlier ε p (t+1))
    (p:Icc (0:ℝ) 1)(pc:p≠critical)(some:∃j:ℕ,below ε p j):
    b^(4/3:ℝ)*|(p:ℝ)-(critical:ℝ)|^(-(4/3:ℝ))≤(crossingLength ε p:ℝ):=by
  let n:=crossingLength ε p
  let δ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun he=>pc (Subtype.ext he)))
  have bad:below ε p n:=by
    dsimp only [n];rw [crossingLength,dite_eq_left some];exact Nat.find_spec some
  have passedBound:b<δ*(n:ℝ)^(3/4:ℝ):=by
    by_contra! h
    exact (guard p n h n (Nat.lt_succ_self _)) bad
  have power:=Real.rpow_le_rpow bp.le passedBound.le (by norm_num:(0:ℝ)≤4/3)
  rw [Real.mul_rpow dp.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ←Real.rpow_mul (Nat.cast_nonneg n),show (3/4:ℝ)*(4/3)=1 by norm_num,Real.rpow_one] at power
  change b^(4/3:ℝ)*δ^(-(4/3:ℝ))≤(n:ℝ)
  rw [Real.rpow_neg dp.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos dp _)]
  simpa only [mul_comm (n:ℝ)] using power

theorem critical_first_square_infinite {ε:ℝ}(lo:ε<1/2):firstSquareLength ε critical=⊤:=by
  have c:minority critical=critical:=by apply Subtype.ext;rw [minority_formula];norm_num [critical]
  have none:¬∃n,below ε critical n:=by
    rintro ⟨n,np,bad⟩
    rw [c,critical_square_crossing_half np] at bad
    exact (not_le_of_gt lo) bad
  rw [firstSquareLength,dite_eq_right none]

theorem first_square_is_attained {ε:ℝ}{p:Icc (0:ℝ) 1}(some:∃j:ℕ,below ε p j):
    firstSquareLength ε p=(crossingLength ε p:WithTop ℕ):=by
  simp only [firstSquareLength,crossingLength,dite_eq_left some]

#print axioms lower_first_square_from_guard
#print axioms critical_first_square_infinite
end KiwiLean.R404.Triangular.Nolin