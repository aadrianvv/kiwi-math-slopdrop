import KiwiLean.R406.VorosSeed
import Mathlib.Topology.Order.Monotone

/-! The componentwise supremum of finite subsolutions is attained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


def eval {n : ℕ} (ψ : ℝ → ℝ) (X : Fin n → ℝ) (t : ℝ) :=
  t + ∑ j, ψ (t / X j)

def feasible {n : ℕ} (ψ : ℝ → ℝ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {X | (∀ i, 0 < X i) ∧ ∀ i, row ψ X i ≤ target δ i}

namespace Kernel
variable {ψ : ℝ → ℝ} (k : Kernel ψ) {n : ℕ}
include k

theorem eval_cont (X : Fin n → ℝ) : Continuous (eval ψ X) := by
  have := k.cont
  unfold eval;fun_prop

theorem eval_le {X Y : Fin n → ℝ} (p : ∀ i, 0 < X i) (h : X ≤ Y)
    {t : ℝ} (tp : 0 ≤ t) : eval ψ Y t ≤ eval ψ X t := by
  apply add_le_add le_rfl
  exact Finset.sum_le_sum fun i _ =>
    k.strict.monotone (div_le_div_of_nonneg_left tp (p i) (h i))

theorem greatest {δ : ℝ} (hp : 0 ≤ δ) (n : ℕ) :
    ∃ U : Fin n → ℝ, IsGreatest (feasible ψ δ) U := by
  let S : Set (Fin n → ℝ) := feasible ψ δ
  obtain ⟨X,p,h⟩ := k.seed δ hp n
  have m : X ∈ S := ⟨p,h⟩
  let A (i : Fin n) := (fun Y => Y i) '' S
  have b (i : Fin n) : BddAbove (A i) := by
    refine ⟨target δ i,?_⟩
    rintro _ ⟨Y,hY,rfl⟩
    exact (k.row_le hY.1 i).trans (hY.2 i)
  let U := fun i => sSup (A i)
  have ub : U ∈ upperBounds S := fun Y hY i => le_csSup (b i) ⟨Y,hY,rfl⟩
  have up (i : Fin n) : 0 < U i := (p i).trans_le (ub m i)
  refine ⟨U,⟨up,fun i => ?_⟩,ub⟩
  have C : IsClosed {t | eval ψ U t ≤ target δ i} :=
    isClosed_le (k.eval_cont U) continuous_const
  have sub : A i ⊆ {t | eval ψ U t ≤ target δ i} := by
    rintro _ ⟨Y,hY,rfl⟩
    exact (k.eval_le hY.1 (ub hY) (hY.1 i).le).trans (hY.2 i)
  exact closure_minimal sub C (csSup_mem_closure ⟨X i,X,m,rfl⟩ (b i))

end Kernel
end Voros
end KiwiLean.R406
