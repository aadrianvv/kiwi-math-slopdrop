import KiwiLean.R406.Phase

/-! Abstract phase bounds used for the Voros equations. The finite approximations carry an extra linear term. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


def target (δ : ℝ) (i : ℕ) := ((i:ℝ)+1/2)*π + δ

structure Kernel (ψ : ℝ → ℝ) where
  cont : Continuous ψ
  strict : StrictMono ψ
  zero : ψ 0 = 0
  half : ψ 1 < π/2
  ceiling : ∀ t : ℝ, ψ t ≤ π
  c : ℝ
  C : ℝ
  cp : 0 < c
  Cp : 0 < C
  lower : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c*t ≤ ψ t
  upper : ∀ t : ℝ, 0 ≤ t → ψ t ≤ C*t

structure Solution (ψ : ℝ → ℝ) (δ : ℝ) (E : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < E i
  mono : StrictMono E
  sum : Summable (fun i => (E i)⁻¹)
  eqn : ∀ i, HasSum (fun j => ψ (E i / E j)) (target δ i)

theorem target_pos {δ : ℝ} (p : 0 ≤ δ) (i : ℕ) : 0 < target δ i := by
  unfold target; positivity

theorem target_mono (δ : ℝ) : StrictMono (target δ) := by
  intro i j h
  unfold target
  gcongr

def row {n : ℕ} (ψ : ℝ → ℝ) (X : Fin n → ℝ) (i : Fin n) :=
  X i + ∑ j, ψ (X i / X j)

namespace Kernel
variable {ψ : ℝ → ℝ} (k : Kernel ψ) {n : ℕ}
include k

theorem nonneg {x : ℝ} (p : 0 ≤ x) : 0 ≤ ψ x :=
  k.zero.symm.trans_le (k.strict.monotone p)

theorem row_le {X : Fin n → ℝ} (p : ∀ i, 0 < X i) (i : Fin n) : X i ≤ row ψ X i :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    k.nonneg (div_nonneg (p _).le (p j).le))

theorem seed (δ : ℝ) (hp : 0 ≤ δ) (n : ℕ) :
    ∃ X : Fin n → ℝ, (∀ i, 0 < X i) ∧ ∀ i, row ψ X i ≤ target δ i := by
  induction n with
  | zero => exact ⟨fun _ => 1, fun _ => zero_lt_one,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨Y,p,h⟩ := ih
    let f := fun t : ℝ => t + (ψ 1 + ∑ j : Fin n, ψ (t / Y j))
    have cont : Continuous f := by
      have := k.cont
      unfold f
      fun_prop
    have l : f 0 < target δ 0 := by
      simp only [f,target,zero_div,k.zero,Finset.sum_const_zero,Nat.cast_zero]
      linarith [k.half]
    obtain ⟨t,ht,pt⟩ := (((cont.continuousAt.eventually (gt_mem_nhds l)).filter_mono
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    change 0 < t at pt
    refine ⟨Fin.cons t Y,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using pt
      | succ j => simpa using p j
    intro i
    cases i using Fin.cases with
    | zero =>
      simpa only [row,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,div_self pt.ne',
        Fin.val_zero] using (show f t ≤ target δ 0 from le_of_lt ht)
    | succ i =>
      simp only [row,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,target,Nat.cast_succ]
      have a := h i
      unfold row target at a
      linarith [k.ceiling (Y i / t)]

end Kernel
end Voros
end KiwiLean.R406
