
import KiwiLean.R404.TriangularRectRSWPorts
import KiwiLean.R404.TriangularRectRSWLocated

/-! The exact fixed-physical-scale macroscopic disk-arm lower
bound, out of the same arm-input packet as the two circuit ports. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory Filter
open scoped ENNReal Classical Topology
noncomputable section

theorem annulusLower_of_rect_arms {ι σ : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {B K : ℝ} (hB : 0<B) (K1 : 1≤K)
    (arms : ∀ j, ∀ᶠ R : ℝ in atTop, ∀ u : Set.Icc (0:ℝ) 1,
      (u:ℝ)∈betweenCritical ((f j).p R) → RectArmPower u ⌊B*R⌋₊ K) :
    ∀ (j : σ) (i : ι) (a b : ℝ), 0<a → a<b → b≤1 →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ R in atTop, c≤(siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b) := by
  intro l i a b a0 ab _b1
  have b0 : 0<b := a0.trans ab
  obtain ⟨δ,q,δ0,q0,_dB,H⟩ := exists_stripWindow_scale (Λ:=|lam|+1) (by positivity) K1 hB
  let j := ⌈max (20*b/a) (10*b/δ)⌉₊
  have ja : 20*b≤(j:ℝ)*a := (div_le_iff₀ a0).mp
    ((le_max_left _ _).trans (Nat.le_ceil _))
  have jd : 10*b≤(j:ℝ)*δ := (div_le_iff₀ δ0).mp
    ((le_max_right _ _).trans (Nat.le_ceil _))
  have Rlarge {c : ℝ} (c0 : 0<c) (x : ℝ) : ∀ᶠ R : ℝ in atTop, x≤c*R :=
    ((tendsto_const_mul_atTop_of_pos c0).mpr
      (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop)).eventually_ge_atTop x
  refine ⟨q^(2*j+1),by positivity,?_⟩
  filter_upwards [NearCriticalMultipointPath.eventually_bounded_parameter (f l), arms l,
    (f l).rounding_eventually (show 0<a/4 by positivity),eventually_gt_atTop (0:ℝ),
    Rlarge δ0 2,Rlarge a0 4,Rlarge b0 1] with R near harr close R0 δR aR bR
  let m := ⌊δ*R⌋₊
  let n := ⌊a*R/2⌋₊
  let w := ⌈4*b*R⌉₊
  have hm : 1≤m := (Nat.le_floor_iff (by positivity : 0≤δ*R)).mpr (by norm_num; linarith only [δR])
  have hn : 1≤n := (Nat.le_floor_iff (by positivity : 0≤a*R/2)).mpr (by norm_num; linarith only [aR])
  have WM : (w:ℝ)≤5*(b*R) := by
    have H := Nat.ceil_lt_add_one (by positivity : 0≤4*b*R)
    linarith only [H,bR]
  have wlow : 4*b*R≤(w:ℝ) := Nat.le_ceil _
  have hw : 0<w := by
    exact_mod_cast (show (0:ℝ)<(w:ℝ) from (by positivity : 0<4*b*R).trans_le wlow)
  have mlow : δ*R/2≤(m:ℝ) := by
    have H : δ*R<(m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [H,δR]
  have nlow : a*R/4≤(n:ℝ) := by
    have H : a*R/2<(n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [H,aR]
  have aspect : w≤j*n := by
    have A : (w:ℝ)≤(j:ℝ)*(n:ℝ) := calc
      _ ≤ _ := WM
      _ = (20*b)*R/4 := by ring
      _ ≤ ((j:ℝ)*a)*R/4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ja R0.le) (by norm_num)
      _ = (j:ℝ)*(a*R/4) := by ring
      _ ≤ (j:ℝ)*(n:ℝ) := mul_le_mul_of_nonneg_left nlow (Nat.cast_nonneg _)
    exact_mod_cast A
  have range : w≤j*m := by
    have A : (w:ℝ)≤(j:ℝ)*(m:ℝ) := calc
      _ ≤ _ := WM
      _ = (10*b)*R/2 := by ring
      _ ≤ ((j:ℝ)*δ)*R/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right jd R0.le) (by norm_num)
      _ = (j:ℝ)*(δ*R/2) := by ring
      _ ≤ (j:ℝ)*(m:ℝ) := mul_le_mul_of_nonneg_left mlow (Nat.cast_nonneg _)
    exact_mod_cast A
  have short : (n:ℝ)/R+a/4≤a := by
    have N : (n:ℝ)≤a*R/2 := Nat.floor_le (by positivity)
    have P : (n:ℝ)/R≤a/2 := (div_le_iff₀ R0).mpr (by linarith only [N])
    linarith only [P,a0]
  have long : b+a/4≤(w:ℝ)/(2*R) := by
    have bw : 2*b≤(w:ℝ)/(2*R) := (le_div_iff₀ (by positivity)).mpr (by linarith only [wlow])
    linarith only [bw,b0,ab]
  exact (H (show 1≤δ*R by linarith only [δR]) near harr).located_arm_lower
    hm R0 (z i) ((f l).points R i) (close i) short long hw hn aspect range

#print axioms annulusLower_of_rect_arms

end
end KiwiLean.R404.Triangular.RectPivotal

