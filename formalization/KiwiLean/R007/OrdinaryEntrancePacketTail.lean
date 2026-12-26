import KiwiLean.R007.DyadicEndpointBudget
import KiwiLean.R007.WholeDyadicAddresses
/-! An actual suffix of the physical dyadic decomposition has an
explicit conditional moment budget. The tail decreases as 2^{-J/2}
independently of the total horizon and the temperature. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset Filter Real

def entranceTailQ : ℝ := 1/sqrt 2
theorem entranceTailQ_mem : 0<entranceTailQ ∧ entranceTailQ<1 := by
  constructor
  · unfold entranceTailQ; positivity
  · exact (div_lt_one (sqrt_pos.mpr (by norm_num))).mpr Real.one_lt_sqrt_two

def tailAddress (m J:ℕ)(i:Fin (Nat.log 2 m+1-J)):PacketIndex m :=
  ⟨J+i.val,by have := i.isLt; omega⟩

theorem suffix_start_dominates (m J:ℕ)(i:Fin (Nat.log 2 m+1-J)):
    2^J≤packetStart (tailAddress m J i):=by
  change 2^J≤2^(J+i.val)
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right J i.val)

theorem true_count_cell_sd {M:ℝ}(mp:0≤M)(j:ℕ) :
    sqrt (6*M^2/(2:ℝ)^j)=sqrt 6*M*entranceTailQ^j:=by
  have K:∀u:ℕ,sqrt ((2:ℝ)^u)=(sqrt 2)^u :=by
    intro u; induction u with
    | zero=>simp
    | succ u ih=>rw [pow_succ,pow_succ (sqrt 2),sqrt_mul (pow_nonneg (by norm_num) _),ih]
  rw [sqrt_div (by positivity),sqrt_mul (by norm_num:0≤(6:ℝ)),sqrt_sq mp,K]
  simp only [entranceTailQ,div_pow,one_pow,mul_one_div]

theorem entrance_suffix_price (m J:ℕ){M:ℝ}(mp:0≤M):
    (∑i:Fin (Nat.log 2 m+1-J),sqrt (6*M^2/(packetStart (tailAddress m J i):ℝ)))≤
         sqrt 6*M*entranceTailQ^J/(1-entranceTailQ):=by
  let s:=Nat.log 2 m+1-J
  have E(i:Fin s):sqrt (6*M^2/(packetStart (tailAddress m J i):ℝ))=
      (sqrt 6*M*entranceTailQ^J)*entranceTailQ^i.val:=by
    change sqrt (6*M^2/((2^(J+i.val):ℕ):ℝ))=_
    rw [Nat.cast_pow,Nat.cast_ofNat,true_count_cell_sd mp,pow_add,←mul_assoc]
  simp_rw [E]
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i:ℕ=>entranceTailQ^i)]
  have gp:=entranceTailQ_mem
  have P₀:0≤sqrt 6*M*entranceTailQ^J:=mul_nonneg (mul_nonneg (sqrt_nonneg _) mp) (pow_nonneg gp.1.le _)
  exact (mul_le_mul_of_nonneg_left (finite_geometric_bound entranceTailQ gp.1.le gp.2 s) P₀).trans_eq (by ring)
#print axioms entrance_suffix_price
end KiwiLean.R007.BlockApprox
