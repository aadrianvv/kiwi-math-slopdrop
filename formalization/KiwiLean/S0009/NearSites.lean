import KiwiLean.S0009.Contrast

/-! Marginal and two-site deficit estimates valid both up to any
drifted stop and under geometric killing. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt.Reaches

variable {V : Tilt} {μ : Measure Word} [IsFiniteMeasure μ] {b : ℤ → ℝ}
    (R : V.Reaches μ b) (bn : ∀ z, 0 ≤ b z)
include R bn

lemma marginal (z : ℤ) {x : ℝ} (p : 0 < x) :
    μ.real {w | x ≤ V.height w z} ≤ b z * exp (1-x) := by
  obtain ⟨n,_,ub,H⟩ := V.height_ticks p
  apply le_trans _ ((R z (Tick {0} n) (tick_stop _ _) (fun w h => by
    rcases h.2 with rfl|e
    · exact tip_nil
    exact e)).trans _)
  · refine measureReal_mono ?_
    intro w hw
    obtain ⟨u,hu,v,hv,q,rfl⟩ := tick_mark_prefix (H w z hw)
    exact ⟨u++v,⟨u,hu,v,hv,rfl⟩,q,mem_univ _,rfl⟩
  apply mul_le_mul_of_nonneg_left _ (bn z)
  rw [V.killed.return_law,V.killed_return]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr V.speed_lt.le)
    (show 1-V.speed ≤ exp (-V.speed) by linarith [add_one_le_exp (-V.speed)]) n).trans
  rw [←Real.exp_nat_mul]
  exact exp_le_exp.mpr (by linarith [V.speed_lt])

lemma deficit {a z : ℤ} (e : z ≠ a) {x : ℝ} (p : 1 ≤ x) (y : ℝ)
    {k : ℝ} (kn : 0 ≤ k) :
    μ.real {w | x ≤ V.height w a ∧ V.height w z ≤ y} ≤
      b a * exp (1-x-k*(x-y) + 3*(z-a).natAbs*V.speed*k*(1+k)*x) := by
  by_cases yn : 0 ≤ y
  case neg =>
    have H : {w | x ≤ V.height w a ∧ V.height w z ≤ y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun w hw => yn ((V.height_nn w z).trans hw.2)
    rw [H,measureReal_empty]
    exact mul_nonneg (bn _) (exp_pos _).le
  obtain ⟨n,lb,ub,H⟩ := V.height_ticks (zero_lt_one.trans_le p)
  let m := ⌊y/V.speed⌋₊
  let A := Tick {0} n ∩ {v | localCount v (z-a) ≤ m}
  have T : Stop A := (tick_stop _ _).subset inter_subset_left
  have sp := V.speed_pos
  apply le_trans _ ((R a A T (fun w h => by
    rcases h.1.2 with rfl|g
    · exact tip_nil
    exact g)).trans _)
  · refine measureReal_mono ?_
    rintro w ⟨lo,hi⟩
    obtain ⟨u,hu,v,hv,q,rfl⟩ := tick_mark_prefix (H w a lo)
    have B : localCount v (z-a) ≤ m := by
      apply Nat.le_floor
      rw [le_div_iff₀ sp,mul_comm]
      unfold height at hi
      rw [localCount_append,localCount_append,(tick_one.mp hu).2] at hi
      exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) sp.le) hi
    exact ⟨u++v,⟨u,hu,v,⟨hv,B⟩,rfl⟩,q,mem_univ _,rfl⟩
  apply mul_le_mul_of_nonneg_left _ (bn a)
  apply (V.gap_words (mul_nonneg kn sp.le) (sub_ne_zero.mpr e)).trans
  apply exp_le_exp.mpr
  apply V.gap_exp (sub_ne_zero.mpr e) p kn lb ub
  rw [mul_comm]
  exact (le_div_iff₀ sp).mp (Nat.floor_le (div_nonneg yn sp.le))

end Tilt.Reaches
end KiwiLean.S0009
