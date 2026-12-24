import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace KiwiLean.S0704

inductive Diamond where
  | o | a | b | t
  deriving DecidableEq

instance : Fintype Diamond where
  elems := {.o, .a, .b, .t}
  complete := by intro x; cases x <;> decide

inductive Upper where
  | O | a1 | a2 | a3 | Bb | T
  deriving DecidableEq

instance : Fintype Upper where
  elems := {.O, .a1, .a2, .a3, .Bb, .T}
  complete := by intro x; cases x <;> decide

inductive State where
  | stateA (d : Diamond)
  | stateB (u : Upper)
  deriving DecidableEq

instance : Fintype State where
  elems := {.stateA .o, .stateA .a, .stateA .b, .stateA .t,
    .stateB .O, .stateB .a1, .stateB .a2, .stateB .a3, .stateB .Bb, .stateB .T}
  complete := by
    intro x
    cases x with
    | stateA d => cases d <;> decide
    | stateB u => cases u <;> decide

def dle (x y : Diamond) : Bool :=
  if x = Diamond.o then true else if y = Diamond.t then true else x == y

def ule (x y : Upper) : Bool :=
  if x = Upper.O then true else if y = Upper.T then true else x == y

def sle : State → State → Bool
  | .stateA x, .stateA y => dle x y
  | .stateA _, .stateB _ => true
  | .stateB _, .stateA _ => false
  | .stateB x, .stateB y => ule x y

def dmeet (x y : Diamond) : Diamond :=
  if dle x y then x else if dle y x then y else .o

def djoin (x y : Diamond) : Diamond :=
  if dle x y then y else if dle y x then x else .t

def umeet (x y : Upper) : Upper :=
  if ule x y then x else if ule y x then y else .O

def ujoin (x y : Upper) : Upper :=
  if ule x y then y else if ule y x then x else .T

def smeet : State → State → State
  | .stateA x, .stateA y => .stateA (dmeet x y)
  | .stateA x, .stateB _ => .stateA x
  | .stateB _, .stateA y => .stateA y
  | .stateB x, .stateB y => .stateB (umeet x y)

def sjoin : State → State → State
  | .stateA x, .stateA y => .stateA (djoin x y)
  | .stateA _, .stateB y => .stateB y
  | .stateB x, .stateA _ => .stateB x
  | .stateB x, .stateB y => .stateB (ujoin x y)

instance : LE Diamond := ⟨fun x y => dle x y = true⟩
instance (x y : Diamond) : Decidable (x ≤ y) := by
  change Decidable (dle x y = true)
  infer_instance
instance : PartialOrder Diamond where
  le_refl := by decide +kernel
  le_trans := by decide +kernel
  le_antisymm := by decide +kernel
instance : Lattice Diamond where
  inf := dmeet
  sup := djoin
  inf_le_left := by decide +kernel
  inf_le_right := by decide +kernel
  le_inf := by decide +kernel
  le_sup_left := by decide +kernel
  le_sup_right := by decide +kernel
  sup_le := by decide +kernel
instance : OrderBot Diamond where
  bot := .o
  bot_le := by decide +kernel
instance : OrderTop Diamond where
  top := .t
  le_top := by decide +kernel

instance : LE Upper := ⟨fun x y => ule x y = true⟩
instance (x y : Upper) : Decidable (x ≤ y) := by
  change Decidable (ule x y = true)
  infer_instance
instance : PartialOrder Upper where
  le_refl := by decide +kernel
  le_trans := by decide +kernel
  le_antisymm := by decide +kernel
instance : Lattice Upper where
  inf := umeet
  sup := ujoin
  inf_le_left := by decide +kernel
  inf_le_right := by decide +kernel
  le_inf := by decide +kernel
  le_sup_left := by decide +kernel
  le_sup_right := by decide +kernel
  sup_le := by decide +kernel
instance : OrderBot Upper where
  bot := .O
  bot_le := by decide +kernel
instance : OrderTop Upper where
  top := .T
  le_top := by decide +kernel

instance : LE State := ⟨fun x y => sle x y = true⟩
instance (x y : State) : Decidable (x ≤ y) := by
  change Decidable (sle x y = true)
  infer_instance
instance : PartialOrder State where
  le_refl := by decide +kernel
  le_trans := by decide +kernel
  le_antisymm := by decide +kernel
instance : Lattice State where
  inf := smeet
  sup := sjoin
  inf_le_left := by decide +kernel
  inf_le_right := by decide +kernel
  le_inf := by decide +kernel
  le_sup_left := by decide +kernel
  le_sup_right := by decide +kernel
  sup_le := by decide +kernel
instance : OrderBot State where
  bot := .stateA .o
  bot_le := by decide +kernel
instance : OrderTop State where
  top := .stateB .T
  le_top := by decide +kernel

def stateIndex : State → Fin 10
  | .stateA .o => 0
  | .stateA .a => 1
  | .stateA .b => 2
  | .stateA .t => 3
  | .stateB .O => 4
  | .stateB .a1 => 5
  | .stateB .a2 => 6
  | .stateB .a3 => 7
  | .stateB .Bb => 8
  | .stateB .T => 9

def Mtable : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, -1, -1, 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, 1, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, -1, -1, -1, -1, 3; 0, 0, 0, 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0, 0, -1; 0, 0, 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 0, 0, 1, -1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def Ptable : Matrix (Fin 10) (Fin 10) ℤ :=
  !![9, 9, 9, 9, 69, 9, 9, 9, 39, 9; 9, 9, 9, 9, 39, 19, 19, 19, 9, 39; 9, 9, 9, 9, 9, 29, 29, 29, 39, 9; 9, 9, 9, 9, 9, 9, 9, 9, 39, 69; 9, 9, 9, 9, 9, 9, 9, 9, 9, 99; 9, 9, 9, 9, 9, 9, 9, 9, 9, 99; 9, 9, 9, 9, 9, 9, 9, 9, 9, 99; 9, 9, 9, 9, 9, 9, 9, 9, 9, 99; 9, 9, 9, 9, 9, 9, 9, 9, 9, 99; 9, 9, 9, 9, 9, 9, 9, 9, 9, 99]

def Ctable : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1; 0, 1, 0, 1, 1, 1, 1, 1, 1, 1; 0, 0, 1, 1, 1, 1, 1, 1, 1, 1; 0, 0, 0, 1, 1, 1, 1, 1, 1, 1; 0, 0, 0, 0, 1, 1, 1, 1, 1, 1; 0, 0, 0, 0, 0, 1, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def M : Matrix State State ℤ := fun x y => Mtable (stateIndex x) (stateIndex y)
def Pnum : Matrix State State ℤ := fun x y => Ptable (stateIndex x) (stateIndex y)
def zeta : Matrix State State ℤ := fun x y => Ctable (stateIndex x) (stateIndex y)

theorem zeta_eq_le (x y : State) : zeta x y = if x ≤ y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem M_mul_zeta : M * zeta = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem zeta_mul_M : zeta * M = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem Pnum_positive : ∀ x y, 0 < Pnum x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem Pnum_rowSums : ∀ x, (∑ y, Pnum x y) = 180 := by
  intro x
  fin_cases x <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem downward_scaled : ∀ x y, 0 ≤ (M * Pnum * zeta) x y := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem upward_scaled : ∀ x y, 0 ≤ (M.transpose * Pnum * zeta.transpose) x y := by
  decide +kernel

def IsUpset (U : Finset State) : Prop :=
  ∀ x ∈ U, ∀ y, x ≤ y → y ∈ U

def StochasticMonotoneScaled (P : Matrix State State ℤ) : Prop :=
  ∀ x y, x ≤ y → ∀ U : Finset State, IsUpset U →
    (∑ u ∈ U, P x u) ≤ ∑ u ∈ U, P y u

set_option maxHeartbeats 800000 in
theorem stochastic_scaled : StochasticMonotoneScaled Pnum := by
  unfold StochasticMonotoneScaled IsUpset
  decide +kernel

def P : Matrix State State ℚ := fun x y => (Pnum x y : ℚ) / 180

def obstruction (Q : Matrix State State ℚ) : ℚ :=
  Q (.stateA .o) (.stateB .Bb) +
    (Q (.stateA .b) (.stateB .a1) + Q (.stateA .b) (.stateB .a2) +
      Q (.stateA .b) (.stateB .a3)) -
    Q (.stateA .a) (.stateB .Bb) -
    (Q (.stateA .t) (.stateB .a1) + Q (.stateA .t) (.stateB .a2) +
      Q (.stateA .t) (.stateB .a3)) -
    Q (.stateA .t) (.stateB .T)

theorem obstruction_P : obstruction P = 7 / 60 := by
  decide +kernel

def MQ : Matrix State State ℚ := M.map (Int.castRingHom ℚ)
def zetaQ : Matrix State State ℚ := zeta.map (Int.castRingHom ℚ)

def RowStochastic (Q : Matrix State State ℚ) : Prop :=
  ∀ x, (∑ y, Q x y) = 1

def DownwardMobius (Q : Matrix State State ℚ) : Prop :=
  ∀ x y, 0 ≤ (MQ * Q * zetaQ) x y

def UpwardMobius (Q : Matrix State State ℚ) : Prop :=
  ∀ x y, 0 ≤ (MQ.transpose * Q * zetaQ.transpose) x y

def StochasticMonotone (Q : Matrix State State ℚ) : Prop :=
  ∀ x y, x ≤ y → ∀ U : Finset State, IsUpset U →
    (∑ u ∈ U, Q x u) ≤ ∑ u ∈ U, Q y u

theorem P_positive : ∀ x y, 0 < P x y := by
  intro x y
  apply div_pos
  · exact_mod_cast Pnum_positive x y
  · norm_num

theorem P_rowStochastic : RowStochastic P := by
  intro x
  change (∑ y, (Pnum x y : ℚ) / 180) = 1
  rw [← Finset.sum_div]
  have h : (∑ y, (Pnum x y : ℚ)) = 180 := by
    exact_mod_cast Pnum_rowSums x
  rw [h]
  norm_num

theorem P_eq_smul : P = (180 : ℚ)⁻¹ • Pnum.map (Int.castRingHom ℚ) := by
  ext x y
  simp [P, div_eq_mul_inv, mul_comm]

theorem downward_P : DownwardMobius P := by
  have hgoal : MQ * P * zetaQ =
      (180 : ℚ)⁻¹ • (M * Pnum * zeta).map (Int.castRingHom ℚ) := by
    simp only [MQ, zetaQ]
    rw [P_eq_smul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  intro x y
  have h : (0 : ℚ) ≤ ((M * Pnum * zeta) x y : ℚ) := by
    exact_mod_cast downward_scaled x y
  have heq := congrFun (congrFun hgoal x) y
  rw [heq]
  simpa using mul_nonneg (show (0 : ℚ) ≤ (180 : ℚ)⁻¹ by norm_num) h

theorem upward_P : UpwardMobius P := by
  have hgoal : MQ.transpose * P * zetaQ.transpose =
      (180 : ℚ)⁻¹ • (M.transpose * Pnum * zeta.transpose).map (Int.castRingHom ℚ) := by
    simp only [MQ, zetaQ]
    have hM : (M.map (Int.castRingHom ℚ)).transpose =
        M.transpose.map (Int.castRingHom ℚ) := rfl
    have hC : (zeta.map (Int.castRingHom ℚ)).transpose =
        zeta.transpose.map (Int.castRingHom ℚ) := rfl
    rw [hM, hC, P_eq_smul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  intro x y
  have h : (0 : ℚ) ≤ ((M.transpose * Pnum * zeta.transpose) x y : ℚ) := by
    exact_mod_cast upward_scaled x y
  have heq := congrFun (congrFun hgoal x) y
  rw [heq]
  simpa using mul_nonneg (show (0 : ℚ) ≤ (180 : ℚ)⁻¹ by norm_num) h

theorem stochastic_P : StochasticMonotone P := by
  intro x y hxy U hU
  have h := stochastic_scaled x y hxy U hU
  have hcast : (∑ u ∈ U, (Pnum x u : ℚ)) ≤ ∑ u ∈ U, (Pnum y u : ℚ) := by
    exact_mod_cast h
  have hdiv := div_le_div_of_nonneg_right hcast (show (0 : ℚ) ≤ 180 by norm_num)
  simpa only [P, ← Finset.sum_div] using hdiv


theorem card_state : Fintype.card State = 10 := by
  decide +kernel

end KiwiLean.S0704
