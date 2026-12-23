module

public import KiwiLean.S0410.VectorMatrix

@[expose] public section

namespace KiwiLean.S0410.RankCommon

open Module KiwiLean.S0410.PolynomialBasis

noncomputable section

variable {K : Type*} [Field K]

theorem rank_fintype_independent {m n R : Type*} [CommSemiring R]
    (A : Matrix m n R) (i j : Fintype n) :
    @Matrix.rank m n R j _ A = @Matrix.rank m n R i _ A := by
  have h : i = j := Subsingleton.elim _ _
  cases h
  rfl

inductive RowCert (n : ℕ) where
  | zero
  | single (i : Fin n)
  | pair (i j : Fin n)

def lookupCert {ι : Type*} [DecidableEq ι] {n : ℕ} :
    List (ι × RowCert n) → ι → RowCert n
  | [], _ => .zero
  | (key, cert) :: table, key' => if key = key' then cert else lookupCert table key'

def evalCert {M : Type*} [AddCommMonoid M] {n : ℕ} (B : Fin n → M) : RowCert n → M
  | .zero => 0
  | .single i => B i
  | .pair i j => B i + B j

theorem natCast_evalCert {ι : Type*} {n : ℕ} (B : Fin n → ι → ℕ) (c : RowCert n) :
    (fun a => (evalCert B c a : K)) = evalCert (fun i a => (B i a : K)) c := by
  cases c <;> funext a <;> simp [evalCert]

theorem evalCert_mem_span {M : Type*} [AddCommGroup M] [Module K M] {n : ℕ}
    (B : Fin n → M) (c : RowCert n) : evalCert B c ∈ Submodule.span K (Set.range B) := by
  cases c with
  | zero => exact Submodule.zero_mem _
  | single i => exact Submodule.subset_span ⟨i, rfl⟩
  | pair i j =>
      exact Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)

theorem rank_le_of_cert {m n : Type*} {r : ℕ} [Fintype m] [Fintype n]
    (A : Matrix m n K) (ρ : Fin r → m) (cert : m → RowCert r)
    (h : ∀ x, A.row x = evalCert (fun i => A.row (ρ i)) (cert x)) : A.rank ≤ r := by
  let B := fun i => A.row (ρ i)
  have hspan : Submodule.span K (Set.range A.row) ≤ Submodule.span K (Set.range B) := by
    apply Submodule.span_le.mpr
    rintro v ⟨x, rfl⟩
    rw [h x]
    exact evalCert_mem_span B (cert x)
  let _ := (Set.finite_range B).fintype
  rw [A.rank_eq_finrank_span_row]
  calc
    finrank K (Submodule.span K (Set.range A.row)) ≤
        finrank K (Submodule.span K (Set.range B)) := Submodule.finrank_mono hspan
    _ ≤ (Set.range B).toFinset.card := finrank_span_le_card _
    _ = Fintype.card (Set.range B) := Set.toFinset_card _
    _ ≤ Fintype.card (Fin r) := Fintype.card_range_le B
    _ = r := by simp

theorem rank_ge_of_pivot {m n : Type*} {r : ℕ} [Fintype m] [Fintype n]
    (A : Matrix m n K) (ρ : Fin r → m) (π : Fin r → n)
    (hlower : (A.submatrix ρ π).IsLowerTriangular)
    (hdiag : ∀ i, A.submatrix ρ π i i = 1) : r ≤ A.rank := by
  let B := fun i => A.row (ρ i)
  have hdet : (A.submatrix ρ π).det ≠ 0 :=
    hlower.det_ne_zero_iff.mpr (by
      intro i
      rw [Matrix.diag, hdiag]
      exact one_ne_zero)
  have hrows : LinearIndependent K (fun i => (A.submatrix ρ π) i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hli : LinearIndependent K B := by
    change LinearIndependent K (fun i => A.row (ρ i))
    apply LinearIndependent.of_comp (v := fun i => A.row (ρ i))
      (LinearMap.funLeft K K π)
    change LinearIndependent K (fun i => (A.submatrix ρ π) i)
    exact hrows
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [Set.finrank] at hcard
  have hspan : Submodule.span K (Set.range B) ≤ Submodule.span K (Set.range A.row) :=
    Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨ρ i, rfl⟩)
  rw [A.rank_eq_finrank_span_row]
  have hm := Submodule.finrank_mono hspan
  simpa using hcard.le.trans hm

theorem rank_eq_of_cert_pivot {m n : Type*} {r : ℕ} [Fintype m] [Fintype n]
    (A : Matrix m n K) (ρ : Fin r → m) (π : Fin r → n) (cert : m → RowCert r)
    (hcert : ∀ x, A.row x = evalCert (fun i => A.row (ρ i)) (cert x))
    (hlower : (A.submatrix ρ π).IsLowerTriangular)
    (hdiag : ∀ i, A.submatrix ρ π i i = 1) : A.rank = r :=
  Nat.le_antisymm (rank_le_of_cert A ρ cert hcert) (rank_ge_of_pivot A ρ π hlower hdiag)

end

end KiwiLean.S0410.RankCommon
