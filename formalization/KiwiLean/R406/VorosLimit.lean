import KiwiLean.R406.VorosCharge

/-! Keep normalized finite systems along a filter and pass the tail inequality to each fixed prefix. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros

open Finset

structure Limit (ψ : ℝ → ℝ) (δ : ℝ) where
  X : ∀ n : ℕ, Batch ψ δ (n+1)
  u : Filter ℕ
  ne : u.NeBot
  top : u ≤ atTop
  y : ℕ → ℝ
  lim : ∀ i, Tendsto (fun n => (X n).Y i) u (𝓝 (y i))

theorem Kernel.limit {ψ : ℝ → ℝ} (k : Kernel ψ) {δ : ℝ} (p : 0 ≤ δ) :
    Nonempty (Limit ψ δ) := by
  let X := fun n => (k.batch p n).some
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ex (i : ℕ) : ∃ t, Tendsto (fun n => (X n).Y i) (u:Filter ℕ) (𝓝 t) := by
    have m : Icc (0:ℝ) 1 ∈ u.map (fun n => (X n).Y i) :=
      mem_map.mpr (Eventually.of_forall fun n => ⟨(X n).nonneg _,(X n).le_one _⟩)
    obtain ⟨w,_,W⟩ := isCompact_Icc.ultrafilter_le_nhds' _ m
    exact ⟨w,W⟩
  choose y hy using ex
  exact ⟨⟨X,u,inferInstance,Ultrafilter.of_le _,y,hy⟩⟩

namespace Limit
variable {ψ : ℝ → ℝ} {δ : ℝ} (T : Limit ψ δ)
attribute [local instance] Limit.ne

theorem norm : T.y 0 = 1 :=
  tendsto_nhds_unique (T.lim 0) (tendsto_const_nhds.congr (fun n => (T.X n).norm.symm))

theorem upto (i : ℕ) : ∀ᶠ n in T.u, i < n+1 :=
  ((eventually_ge_atTop i).filter_mono T.top).mono fun _ e => Nat.lt_succ_iff.mpr e

theorem prefix_limit (k : Kernel ψ) {i : ℕ} (p : 0 < T.y i) (m : ℕ) :
    Tendsto (fun n => ∑ j ∈ range m, ψ ((T.X n).Y j / (T.X n).Y i)) T.u
      (𝓝 (∑ j ∈ range m, ψ (T.y j / T.y i))) :=
  tendsto_finsetSum _ fun j _ => k.cont.continuousAt.tendsto.comp
    ((T.lim j).div (T.lim i) p.ne')

theorem remainder (k : Kernel ψ) {i : ℕ} (p : 0 < T.y i) (m : ℕ) :
    (target δ i - ∑ j ∈ range m, ψ (T.y j / T.y i)) * T.y i ≤
      (1+k.C/k.c) * (target δ m * T.y m) := by
  apply le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.sub (T.prefix_limit k p m)).mul (T.lim i))
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul (T.lim m)))
  filter_upwards [T.upto i,T.upto m] with n a b
  exact (T.X n).remainder k a b

end Limit
end Voros
end KiwiLean.R406
