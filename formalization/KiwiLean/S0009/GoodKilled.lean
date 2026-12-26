import KiwiLean.S0009.LowThreat
import KiwiLean.S0009.KilledLength
import KiwiLean.S0009.KilledBand

/-! A killed excursion with a high forward peak, a controlled
left-hand field, bounded duration and range, and prescribed parity.
The lower bound retains the spatial factor x. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt

def GoodKilled (V : Tilt) (x : ℝ) (r : ℕ) :=
  {w | w ∈ V.BandEvent x r ∧ w ∉ V.Long x ∧ w ∉ V.Far (4*x) ∧
    ∀ z : ℤ, z*V.speed ≤ -2 → V.height w z < x/2}

def loss (x : ℝ) := 3*exp (-1)*exp (-x) + (2048*33*64*exp 1)*((x/8)^2*exp (-(x/8)))

lemma loss_small : Tendsto loss atTop (𝓝 0) := by
  have B : Tendsto (fun x : ℝ => x/8) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  simpa only [Function.comp_def,mul_zero,add_zero] using!
    (tendsto_exp_neg_atTop_nhds_zero.const_mul (3*exp (-1))).add
      (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp B).const_mul (2048*33*64*exp 1))

lemma loss_exp (x : ℝ) : loss x*exp (1-x) =
    exp (-(2*x)) + 2*exp (-(4*x)/2) + 2048*x^2*(33*exp (2-9*x/8)) := by
  unfold loss
  rw [add_mul,mul_assoc _ (exp (-x)),←exp_add,mul_assoc (3:ℝ),←exp_add,
    mul_assoc _ (_^2*exp _),mul_assoc ((x/8)^2),←exp_add,
    show -(4*x)/2 = -(2*x) by ring,show -1+(-x+(1-x)) = -(2*x) by ring,
    show 2-9*x/8 = 1+(-(x/8)+(1-x)) by ring,exp_add 1]
  ring

variable (V : Tilt)

lemma good_cover {x : ℝ} (p : 0 < x) (r : ℕ) (a : ℤ) :
    let N := ⌈4*x/V.speed⌉₊
    V.BandEvent x r ∩ {w | x ≤ V.height w a} ⊆
      V.GoodKilled x r ∩ {w | x ≤ V.height w a} ∪
      (V.Long x ∪ V.Far (4*x)) ∪
      ({w | x ≤ V.height w a} ∩ V.Threat x (-↑N) N) := by
  intro N w h
  by_cases q : w ∈ V.Long x ∪ V.Far (4*x)
  · exact Or.inl (Or.inr q)
  have L : w ∉ V.Long x := fun e => q (Or.inl e)
  have F : w ∉ V.Far (4*x) := fun e => q (Or.inr e)
  by_cases B : ∀ z : ℤ, z*V.speed ≤ -2 → V.height w z < x/2
  · exact Or.inl (Or.inl ⟨⟨h.1,L,F,B⟩,h.2⟩)
  push Not at B
  obtain ⟨z,l,u⟩ := B
  have E := V.speed_pos
  have D : z ≤ 0 := by
    exact_mod_cast nonpos_of_mul_nonpos_left (show (z:ℝ)*V.speed ≤ 0 by linarith) E
  have G : 1 ≤ localCount w z := by
    by_contra! e
    simp only [height,show localCount w z = 0 by omega,Nat.cast_zero,mul_zero] at u
    linarith
  obtain ⟨v,hv,t,rfl⟩ := tick_split (k := 1) (S := {z}) G
  have T : V.dist z < 4*x := lt_of_not_ge fun f =>
    F ⟨v,t,rfl,by rw [(tick_one.mp hv).2];exact f⟩
  have U : (z.natAbs:ℝ) ≤ N := ((lt_div_iff₀ E).mpr T).le.trans (Nat.le_ceil _)
  have A : z.natAbs ≤ N := by exact_mod_cast U
  exact Or.inr ⟨h.2,z,by simp only [segment,mem_Icc];omega,l,u⟩

lemma good_site {x : ℝ} (p : 128 ≤ x) (q : V.speed*x ≤ 1/8) (s : loss x ≤ exp (-10)/160)
    (r : ℕ) (a : ℤ) (l : 3 ≤ a*V.speed) (u : a*V.speed ≤ 4) :
    exp (-10)/160*exp (1-x) ≤ V.experiment.real
      (V.GoodKilled x r ∩ {w | x ≤ V.height w a}) := by
  let N := ⌈4*x/V.speed⌉₊
  have E := V.speed_pos
  have P : 0 < x := by linarith
  have B : N*V.speed ≤ 4*x+1 := by
    have H : (N:ℝ) < 4*x/V.speed+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(lt_div_iff₀ E).mp (show (N:ℝ)-1 < 4*x/V.speed by linarith),V.speed_lt]
  have C := V.band_site p q r a l u
  have K := (C.trans (measureReal_mono (V.good_cover P r a))).trans (measureReal_union_le _ _)
  have H := K.trans (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add (V.long_tail x) (V.far_killed (4*x)))))) (V.threat_bound p l B))
  have J := mul_le_mul_of_nonneg_right s (exp_pos (1-x)).le
  rw [loss_exp] at J
  linarith

theorem good_killed : ∀ᶠ x in atTop, ∀ W : Tilt, W.speed*x ≤ 1/8 → ∀ r : ℕ,
    localConstant (exp (-10)/160)*x*exp (-x) ≤ W.experiment.real (W.GoodKilled x r) := by
  filter_upwards [eventually_ge_atTop (128:ℝ),loss_small.eventually
    (ge_mem_nhds (show (0:ℝ) < exp (-10)/160 by positivity))] with x p s
  intro W q r
  exact W.band_lower p q (by positivity) (W.good_site p q s r)

end Tilt
end KiwiLean.S0009
