module

public import KiwiLean.S0410.RankCommon
public import KiwiLean.S0410.ExponentEnum

@[expose] public section

namespace KiwiLean.S0410.Ranks.Rank2

open KiwiLean.S0410 RankCommon ExponentEnum Level PolynomialBasis VectorMatrix

noncomputable section

variable {K : Type*} [Field K]

local instance (d : ℕ) : Fintype (E d) := exponentFintype d

abbrev Row := Fin 4 × E 7

def A : Matrix Row (E 2) K :=
  traceMatrix (show 2 ≤ 9 by decide) (midValues (K:=K))

def A0 : Matrix Row (E 2) ℕ :=
  fun (i, b) a => midValuesNat (exponentSum (show 2 ≤ 9 by decide) a b) i

theorem A_eq_cast : A (K:=K) = A0.map (fun n => (n : K)) := by
  ext ⟨i, b⟩ a
  rfl

def ρ : Fin 6 → Row :=
  ![(0, ⟨![0,3,4], by decide⟩), (0, ⟨![0,2,5], by decide⟩), (0, ⟨![0,1,6], by decide⟩), (1, ⟨![1,5,1], by decide⟩), (1, ⟨![1,4,2], by decide⟩), (1, ⟨![0,5,2], by decide⟩)]

def π : Fin 6 → E 2 :=
  ![⟨![0,0,2], by decide⟩, ⟨![0,1,1], by decide⟩, ⟨![0,2,0], by decide⟩, ⟨![1,0,1], by decide⟩, ⟨![1,1,0], by decide⟩, ⟨![2,0,0], by decide⟩]

def rowKey (x : Row) : Fin 4 × Triple :=
  (x.1, Triple.ofFun x.2.val)

def certTable : List ((Fin 4 × Triple) × RowCert 6) := [
    ((0, ⟨0,1,6⟩), .single 2),
    ((0, ⟨0,2,5⟩), .single 1),
    ((0, ⟨0,3,4⟩), .single 0),
    ((1, ⟨0,5,2⟩), .single 5),
    ((1, ⟨1,4,2⟩), .single 4),
    ((1, ⟨1,5,1⟩), .single 3),
    ((1, ⟨2,3,2⟩), .single 2),
    ((1, ⟨2,4,1⟩), .single 1),
    ((1, ⟨2,5,0⟩), .single 0),
    ((2, ⟨4,3,0⟩), .single 5),
    ((2, ⟨5,2,0⟩), .single 4),
    ((2, ⟨6,1,0⟩), .single 2),
    ((3, ⟨0,0,7⟩), .single 2),
    ((3, ⟨0,1,6⟩), .single 1),
    ((3, ⟨0,2,5⟩), .single 0),
    ((3, ⟨2,1,4⟩), .single 5),
    ((3, ⟨3,0,4⟩), .single 4),
    ((3, ⟨3,1,3⟩), .single 3),
    ((3, ⟨4,0,3⟩), .single 1),
    ((3, ⟨4,1,2⟩), .single 0)
]

def cert (x : Row) : RowCert 6 :=
  lookupCert certTable (rowKey x)

theorem cert_ok_nat (x : Row) :
    A0.row x = evalCert (fun i => A0.row (ρ i)) (cert x) := by
  rcases x with ⟨i, b⟩
  fin_cases i <;> fin_cases b <;> decide +kernel

theorem cert_ok (x : Row) :
    (A (K:=K)).row x = evalCert (fun i => (A (K:=K)).row (ρ i)) (cert x) := by
  rw [A_eq_cast]
  change (fun a => (A0.row x a : K)) =
    evalCert (fun i a => (A0.row (ρ i) a : K)) (cert x)
  rw [cert_ok_nat]
  exact natCast_evalCert (fun i => A0.row (ρ i)) (cert x)

theorem pivot_lower_nat : (A0.submatrix ρ π).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  fin_cases i <;> fin_cases j <;> (try norm_num at hij) <;> decide +kernel

theorem pivot_lower : ((A (K:=K)).submatrix ρ π).IsLowerTriangular := by
  intro i j hij
  have h := pivot_lower_nat (i:=i) (j:=j) hij
  rw [A_eq_cast]
  change ((A0.submatrix ρ π i j : ℕ) : K) = 0
  rw [h]
  simp

theorem pivot_diag_nat (i : Fin 6) : A0.submatrix ρ π i i = 1 := by
  fin_cases i <;> decide +kernel

theorem pivot_diag (i : Fin 6) : (A (K:=K)).submatrix ρ π i i = 1 := by
  rw [A_eq_cast]
  change ((A0.submatrix ρ π i i : ℕ) : K) = 1
  rw [pivot_diag_nat]
  simp

theorem rank_eq : (A (K:=K)).rank = 6 :=
  rank_eq_of_cert_pivot (A (K:=K)) ρ π cert cert_ok pivot_lower pivot_diag

end

end KiwiLean.S0410.Ranks.Rank2
