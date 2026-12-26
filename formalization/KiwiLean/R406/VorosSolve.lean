import KiwiLean.R406.VorosVanish

/-! An elementary existence theorem for the phase equations with half-integer targets plus a nonnegative offset. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros

open Finset
namespace Limit
variable {ψ : ℝ → ℝ} {δ : ℝ} (T : Limit ψ δ)

theorem exact_sum (k : Kernel ψ) (hp : 0 ≤ δ) (i : ℕ) :
    HasSum (fun j => ψ (T.y j / T.y i)) (target δ i) := by
  have p := T.pos k hp i
  have s : Summable (fun j => ψ (T.y j / T.y i)) := by
    refine summable_of_sum_range_le ?_ (T.partial_le k p)
    exact fun j => k.nonneg (div_nonneg (T.nonneg _) p.le)
  have t : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop i).mono fun _ e => by omega
  have a := s.hasSum.tendsto_sum_nat
  have u := le_of_tendsto a (Eventually.of_forall (T.partial_le k p))
  have v := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.sub (a.comp t)).mul_const (T.y i))
    ((T.vanishing k).const_mul (1+k.C/k.c))
    (Eventually.of_forall fun m => T.remainder k p (2*m))
  rw [mul_zero] at v
  have e := u.antisymm (by nlinarith)
  exact e ▸ s.hasSum

end Limit

theorem Kernel.solve {ψ : ℝ → ℝ} (k : Kernel ψ) {δ : ℝ} (hp : 0 ≤ δ) :
    ∃ E, Solution ψ δ E := by
  obtain ⟨T⟩ := k.limit hp
  let E := fun i => (T.y i)⁻¹
  have P (i) := T.pos k hp i
  have a : ∀ i, HasSum (fun j => ψ (E i / E j)) (target δ i) := by
    intro i
    simpa only [E,inv_div_inv] using T.exact_sum k hp i
  refine ⟨E,fun i => inv_pos.mpr (P _),?_,by simpa only [E,inv_inv] using T.summable k,a⟩
  intro i j ij
  have b : E i ≤ E j := inv_anti₀ (P j) (T.anti ij.le)
  refine b.lt_of_ne fun e => ?_
  have h := a i
  rw [e] at h
  exact (target_mono δ ij).ne (h.unique (a j))

#print axioms Kernel.solve
end Voros
end KiwiLean.R406
