import KiwiLean.S0009.Horizon
import KiwiLean.S0009.KilledResidual

/-! No block of a sufficiently fine regular grid has a macroscopic
oscillation, with uniformly high probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

lemma horizon_arrival (n : ℕ) (z : ℤ) :
    (V.horizon n).real (arrives z) ≤ V.corr z :=
  (V.paid_prefix (pass_stop _) n).trans_eq (V.killed_pass z)

lemma far_horizon (n : ℕ) (u : ℝ) :
    (V.horizon n).real (V.Far u) ≤ 2*exp (-u/2) := by
  let k := ⌈u/V.speed⌉₊
  have E := V.speed_pos
  have L : u ≤ k*V.speed := (div_le_iff₀ E).mp (Nat.le_ceil _)
  have H : V.Far u ⊆ arrives k ∪ arrives (-↑k) := by
    rintro _ ⟨v,t,rfl,hv⟩
    have B : k ≤ (tip v).natAbs := Nat.ceil_le.mpr ((div_le_iff₀ E).mpr hv)
    rcases le_total 0 (tip v) with e|e
    · obtain ⟨w,hw,q,rfl⟩ := crosses (w := v) (z := k) (Or.inl ⟨by omega,by omega⟩)
      exact Or.inl ⟨w,hw,q++t,mem_univ _,by simp⟩
    obtain ⟨w,hw,q,rfl⟩ := crosses (w := v) (z := -↑k) (Or.inr ⟨by omega,by omega⟩)
    exact Or.inr ⟨w,hw,q++t,mem_univ _,by simp⟩
  apply (measureReal_mono H).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (V.horizon_arrival _ _) (V.horizon_arrival _ _)).trans
  rw [corr_neg,two_mul]
  have C : V.corr k ≤ exp (-u/2) := by
    apply (V.corr_small k).trans
    unfold dist
    rw [Int.natAbs_natCast]
    exact exp_le_exp.mpr (by linarith)
  exact add_le_add C C


end Tilt

def swing (m j : ℕ) (u : ℝ) : Set Path :=
  {p | ∃ i ≤ m, u*√m ≤ |(position (shift p j) i:ℝ)|}

theorem Simple.swing_bound {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, ∀ u : ℝ,
      μ.real (swing m j u) ≤ exp 1 * (2*exp (-u/2)) := by
  filter_upwards [Tilt.at_scale zero_lt_one] with m d
  intro j u
  obtain ⟨V,e,s⟩ := d
  rw [show exp 1 = exp ((1:ℝ)^2) by norm_num]
  apply le_trans _ (mul_le_mul_of_nonneg_left (V.far_horizon m u) (exp_pos _).le)
  apply V.horizon_price S j m e s
  rintro p ⟨i,hi,H⟩ w l hw
  change w.length = m at l
  obtain ⟨v,t,rfl,L⟩ := word_cut (w := w) (i := i) (by omega)
  rw [←L,hw.left.tip_eq] at H
  refine ⟨v,t,rfl,?_⟩
  rw [Tilt.dist,←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  linarith [mul_le_mul_of_nonneg_right H V.speed_pos.le,congrArg (fun z => u*z) e]

def poorGrid (K m : ℕ) (ε : ℝ) :=
  ⋃ i ∈ Finset.range K, swing m (i*m) (ε*√K)

lemma Simple.grid_bound {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    (ε : ℝ) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, μ.real (poorGrid K m ε) ≤
      K * (exp 1 * (2*exp (-(ε*√K)/2))) := by
  filter_upwards [S.swing_bound] with m d
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (s := Finset.range K) (fun i _ => d (i*m) (ε*√K))).trans
  simp

end KiwiLean.S0009
