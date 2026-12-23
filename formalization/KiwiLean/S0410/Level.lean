module

public import KiwiLean.S0410.VectorAlgebra

@[expose] public section

set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace KiwiLean.S0410.Level

open Module MvPolynomial KiwiLean.S0410.VectorApolar KiwiLean.S0410.VectorAlgebra
open KiwiLean.S0410.PolynomialBasis

noncomputable section

variable {K : Type*} [Field K]

abbrev E (r : ℕ) := Exponent (Fin 3) r

def e036 : E 9 := ⟨![0,3,6], by decide⟩
def e252 : E 9 := ⟨![2,5,2], by decide⟩
def e630 : E 9 := ⟨![6,3,0], by decide⟩
def e414 : E 9 := ⟨![4,1,4], by decide⟩
def e027 : E 9 := ⟨![0,2,7], by decide⟩

def midValuesNat (a : E 9) : Fin 4 → ℕ :=
  ![if a = e036 then 1 else 0,
    if a = e252 then 1 else 0,
    if a = e630 then 1 else 0,
    if a = e414 ∨ a = e027 then 1 else 0]

def midValues (a : E 9) : Fin 4 → K :=
  fun i => (midValuesNat a i : K)

noncomputable def midTop : H (Fin 3) K 9 →ₗ[K] (Fin 4 → K) :=
  traceFromValues midValues

@[simp] theorem midTop_on_basis (a : E 9) :
    midTop (homogeneousBasis (K:=K) 9 a) = midValues a :=
  traceFromValues_on_basis midValues a

theorem midValues_e036 : midValues (K:=K) e036 = ![1,0,0,0] := by
  classical
    have h₁ : e036 ≠ e252 := by decide
    have h₂ : e036 ≠ e630 := by decide
    have h₃ : e036 ≠ e414 := by decide
    have h₄ : e036 ≠ e027 := by decide
    funext i
    fin_cases i <;> simp_all [midValues, midValuesNat]

theorem midValues_e252 : midValues (K:=K) e252 = ![0,1,0,0] := by
  classical
    have h₁ : e252 ≠ e036 := by decide
    have h₂ : e252 ≠ e630 := by decide
    have h₃ : e252 ≠ e414 := by decide
    have h₄ : e252 ≠ e027 := by decide
    funext i
    fin_cases i <;> simp_all [midValues, midValuesNat]

theorem midValues_e630 : midValues (K:=K) e630 = ![0,0,1,0] := by
  classical
    have h₁ : e630 ≠ e036 := by decide
    have h₂ : e630 ≠ e252 := by decide
    have h₃ : e630 ≠ e414 := by decide
    have h₄ : e630 ≠ e027 := by decide
    funext i
    fin_cases i <;> simp_all [midValues, midValuesNat]

theorem midValues_e414 : midValues (K:=K) e414 = ![0,0,0,1] := by
  classical
    have h₁ : e414 ≠ e036 := by decide
    have h₂ : e414 ≠ e252 := by decide
    have h₃ : e414 ≠ e630 := by decide
    funext i
    fin_cases i <;> simp_all [midValues, midValuesNat]

theorem midTop_surjective : Function.Surjective (midTop (K:=K)) := by
  intro v
  let p : H (Fin 3) K 9 :=
    v 0 • homogeneousBasis (K:=K) 9 e036 +
    v 1 • homogeneousBasis (K:=K) 9 e252 +
    v 2 • homogeneousBasis (K:=K) 9 e630 +
    v 3 • homogeneousBasis (K:=K) 9 e414
  refine ⟨p, ?_⟩
  funext i
  fin_cases i <;>
    simp [p, midValues_e036, midValues_e252, midValues_e630, midValues_e414]

theorem mid_top_finrank : finrank K (grade (midTop (K:=K)) 9) = 4 := by
  calc
    finrank K (grade (midTop (K:=K)) 9) = finrank K (Fin 4 → K) :=
      grade_top_finrank_of_surjective (midTop (K:=K)) midTop_surjective
    _ = 4 := by simp

theorem mid_level_pairing_injective (r : ℕ) (hr : r ≤ 9) :
    Function.Injective (topMul (midTop (K:=K)) hr) := by
  exact topMul_injective (K:=K) (d:=9) (r:=r) (midTop (K:=K)) hr

end

end KiwiLean.S0410.Level
