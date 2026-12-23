module

public import KiwiLean.S0410.RankCommon
public import KiwiLean.S0410.ExponentEnum

@[expose] public section

namespace KiwiLean.S0410.Ranks.Rank5

open KiwiLean.S0410 RankCommon ExponentEnum Level PolynomialBasis VectorMatrix

noncomputable section

variable {K : Type*} [Field K]

local instance (d : ℕ) : Fintype (E d) := exponentFintype d

abbrev Row := Fin 4 × E 4

def A : Matrix Row (E 5) K :=
  traceMatrix (show 5 ≤ 9 by decide) (midValues (K:=K))

def A0 : Matrix Row (E 5) ℕ :=
  fun (i, b) a => midValuesNat (exponentSum (show 5 ≤ 9 by decide) a b) i

theorem A_eq_cast : A (K:=K) = A0.map (fun n => (n : K)) := by
  ext ⟨i, b⟩ a
  rfl

def ρ : Fin 21 → Row :=
  ![(0, ⟨![0,3,1], by decide⟩), (0, ⟨![0,2,2], by decide⟩), (0, ⟨![0,1,3], by decide⟩), (0, ⟨![0,0,4], by decide⟩), (1, ⟨![2,1,1], by decide⟩), (1, ⟨![2,0,2], by decide⟩), (3, ⟨![3,1,0], by decide⟩), (3, ⟨![3,0,1], by decide⟩), (1, ⟨![1,3,0], by decide⟩), (1, ⟨![1,2,1], by decide⟩), (1, ⟨![1,1,2], by decide⟩), (3, ⟨![2,1,1], by decide⟩), (1, ⟨![0,4,0], by decide⟩), (1, ⟨![0,3,1], by decide⟩), (1, ⟨![0,2,2], by decide⟩), (3, ⟨![1,1,2], by decide⟩), (3, ⟨![1,0,3], by decide⟩), (2, ⟨![3,1,0], by decide⟩), (3, ⟨![0,1,3], by decide⟩), (2, ⟨![2,2,0], by decide⟩), (2, ⟨![1,3,0], by decide⟩)]

def π : Fin 21 → E 5 :=
  ![⟨![0,0,5], by decide⟩, ⟨![0,1,4], by decide⟩, ⟨![0,2,3], by decide⟩, ⟨![0,3,2], by decide⟩, ⟨![0,4,1], by decide⟩, ⟨![0,5,0], by decide⟩, ⟨![1,0,4], by decide⟩, ⟨![1,1,3], by decide⟩, ⟨![1,2,2], by decide⟩, ⟨![1,3,1], by decide⟩, ⟨![1,4,0], by decide⟩, ⟨![2,0,3], by decide⟩, ⟨![2,1,2], by decide⟩, ⟨![2,2,1], by decide⟩, ⟨![2,3,0], by decide⟩, ⟨![3,0,2], by decide⟩, ⟨![3,1,1], by decide⟩, ⟨![3,2,0], by decide⟩, ⟨![4,0,1], by decide⟩, ⟨![4,1,0], by decide⟩, ⟨![5,0,0], by decide⟩]

def rowKey (x : Row) : Fin 4 × Triple :=
  (x.1, Triple.ofFun x.2.val)

def certTable : List ((Fin 4 × Triple) × RowCert 21) := [
    ((0, ⟨0,0,4⟩), .single 3),
    ((0, ⟨0,1,3⟩), .single 2),
    ((0, ⟨0,2,2⟩), .single 1),
    ((0, ⟨0,3,1⟩), .single 0),
    ((1, ⟨0,2,2⟩), .single 14),
    ((1, ⟨0,3,1⟩), .single 13),
    ((1, ⟨0,4,0⟩), .single 12),
    ((1, ⟨1,1,2⟩), .single 10),
    ((1, ⟨1,2,1⟩), .single 9),
    ((1, ⟨1,3,0⟩), .single 8),
    ((1, ⟨2,0,2⟩), .single 5),
    ((1, ⟨2,1,1⟩), .single 4),
    ((1, ⟨2,2,0⟩), .single 3),
    ((2, ⟨1,3,0⟩), .single 20),
    ((2, ⟨2,2,0⟩), .single 19),
    ((2, ⟨3,1,0⟩), .single 17),
    ((2, ⟨4,0,0⟩), .single 14),
    ((3, ⟨0,0,4⟩), .pair 2 19),
    ((3, ⟨0,1,3⟩), .single 18),
    ((3, ⟨0,2,2⟩), .single 0),
    ((3, ⟨1,0,3⟩), .single 16),
    ((3, ⟨1,1,2⟩), .single 15),
    ((3, ⟨2,0,2⟩), .single 12),
    ((3, ⟨2,1,1⟩), .single 11),
    ((3, ⟨3,0,1⟩), .single 7),
    ((3, ⟨3,1,0⟩), .single 6),
    ((3, ⟨4,0,0⟩), .single 1)
]

def cert (x : Row) : RowCert 21 :=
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

theorem pivot_diag_nat (i : Fin 21) : A0.submatrix ρ π i i = 1 := by
  fin_cases i <;> decide +kernel

theorem pivot_diag (i : Fin 21) : (A (K:=K)).submatrix ρ π i i = 1 := by
  rw [A_eq_cast]
  change ((A0.submatrix ρ π i i : ℕ) : K) = 1
  rw [pivot_diag_nat]
  simp

theorem rank_eq : (A (K:=K)).rank = 21 :=
  rank_eq_of_cert_pivot (A (K:=K)) ρ π cert cert_ok pivot_lower pivot_diag

end

end KiwiLean.S0410.Ranks.Rank5
