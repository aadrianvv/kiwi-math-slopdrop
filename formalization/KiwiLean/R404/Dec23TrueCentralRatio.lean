import KiwiLean.R404.Dec23AnimalJoinProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Genuine all-n relative control without any arm, tail, or lower mass
hypothesis on the rare-event scale n|p-1/2|→0. At the wider square-root
scale, a polynomial floor for the actual critical masses suffices. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm AnimalTilt

private theorem positive_singleton_mass (p : Icc (0:ℝ) 1) (p0:0<(p:ℝ)) (p1:(p:ℝ)<1) :
    0<fullVolumeMass p 1 := by
  let a : Animal 1 := ⟨{0},by simp,by simp,by
    intro x h
    obtain rfl : x=0 := by simpa using h
    exact Walk.refl (by simp)⟩
  have prob := animalAtom_probability p a
  have incl : animalAtom a ⊆ {ω : Config | clusterVolume ω=((1:ℕ):ℕ∞)} := by
    rw [← animalAtom_partition (n:=1) (by decide)]
    exact subset_iUnion _ _
  apply lt_of_lt_of_le _ (measureReal_mono (μ:=siteLaw p) incl (measure_ne_top _ _))
  rw [prob]
  exact mul_pos (pow_pos p0 _) (pow_pos (sub_pos.mpr p1) _)

theorem positive_exact_mass (p : Icc (0:ℝ) 1) (p0:0<(p:ℝ)) (p1:(p:ℝ)<1) {n : ℕ} (hn:0<n) :
    0<fullVolumeMass p n := by
  have one := positive_singleton_mass p p0 p1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => exact one
  | succ k ih =>
    have le := AnimalJoin.cluster_supermultiplicative p (Nat.succ_pos k) (by decide : 0<1)
    simpa only [Nat.cast_one,one_mul] using lt_of_lt_of_le (mul_pos (ih (Nat.succ_pos _)) one) le

private theorem centered_ratio_bounds {n m : ℕ} (mn:m≤9*n) {u:ℝ} (small:|u|≤1/2) :
    exp (-(20*(n:ℝ)*|u|)) ≤ ratio n m u ∧ ratio n m u ≤ exp (20*(n:ℝ)*|u|) := by
  have L:=log_ratio mn small
  have positive:=ratio_pos (n:=n) (m:=m) small
  have nu: (0:ℝ)≤n := Nat.cast_nonneg _
  have mu: (0:ℝ)≤m := Nat.cast_nonneg _
  have mb: (m:ℝ) ≤9*n := by exact_mod_cast mn
  have ab : |(n:ℝ)-m| ≤ 9*n := abs_le.mpr ⟨by linarith,by linarith⟩
  have g : |((n:ℝ)-m)*u|≤9*n*|u| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ab (abs_nonneg _)
  have both:=abs_le.mp g
  have sq : u^2≤(1/2:ℝ)*|u| := by
    rw [←sq_abs u,pow_two]
    exact mul_le_mul_of_nonneg_right small (abs_nonneg _)
  have err:=mul_le_mul_of_nonneg_left sq (show 0≤20*(n:ℝ) by positivity)
  have nc:0≤(n:ℝ)*|u|:=by positivity
  constructor
  · rw [← Real.exp_log positive]
    exact Real.exp_le_exp.mpr (by nlinarith only [L.1,both.1,err,nc])
  · rw [←Real.exp_log positive]
    exact Real.exp_le_exp.mpr (by nlinarith only [L.2,both.2,nc])

theorem central_unregularized_finite {n:ℕ} (hn:0<n) (p:Icc (0:ℝ) 1)
    (small:|2*(p:ℝ)-1|≤1/2) :
    let a:=20*(n:ℝ)*|2*(p:ℝ)-1|
    exp (-a)*fullVolumeMass critical n ≤ fullVolumeMass p n ∧
      fullVolumeMass p n ≤ exp a*fullVolumeMass critical n := by
  intro a
  let u:=2*(p:ℝ)-1
  let w (a : Animal n):=(1/2:ℝ)^n*(1/2:ℝ)^(animalBoundary a.val).card
  have hs : HasSum w (fullVolumeMass critical n) := by
    simpa only [w,critical,show 1-(1/2:ℝ)=1/2 by norm_num] using hasSum_animal_size_law critical hn
  have hp := hasSum_animal_size_law p hn
  have identity (x:Animal n) : ratio n (animalBoundary x.val).card u*w x =
      (p:ℝ)^n*(1-(p:ℝ))^(animalBoundary x.val).card := by
    dsimp only [ratio,u,w]
    calc _ = ((1+(2*(p:ℝ)-1))*(1/2))^n*((1-(2*(p:ℝ)-1))*(1/2))^(animalBoundary x.val).card := by
             rw [mul_pow,mul_pow]; ring
         _ = _ := by congr 2 <;> ring
  have compare (x:Animal n) := centered_ratio_bounds
    (show (animalBoundary x.val).card≤9*n from (animalBoundary_card_le _).trans_eq (congrArg (9*·) x.property.1)) small
  constructor
  · apply hasSum_le _ (hs.mul_left (exp (-a))) hp
    intro x
    rw [←identity x]
    exact mul_le_mul_of_nonneg_right (compare x).1 (by dsimp only [w];positivity)
  · apply hasSum_le _ hp (hs.mul_left (exp a))
    intro x
    rw [←identity x]
    exact mul_le_mul_of_nonneg_right (compare x).2 (by dsimp only [w];positivity)

theorem central_unregularized_ratio {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n:ℕ=>(n:ℝ)*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  let t (n:ℕ):=20*((n:ℝ)*|2*(p n:ℝ)-1|)
  have zero : Tendsto t atTop (𝓝 0) := by simpa only [t,mul_zero] using scale.const_mul 20
  have down : Tendsto (fun n=>exp (-(t n))) atTop (𝓝 1) := by
    rw [←Real.exp_zero]; exact Real.continuous_exp.continuousAt.tendsto.comp (by simpa using zero.neg)
  have up : Tendsto (fun n=>exp (t n)) atTop (𝓝 1) := by
    rw [←Real.exp_zero]; exact Real.continuous_exp.continuousAt.tendsto.comp zero
  have eventual : ∀ᶠ n:ℕ in atTop, exp (-(t n))≤ fullVolumeMass (p n) n/fullVolumeMass critical n ∧
      fullVolumeMass (p n) n/fullVolumeMass critical n ≤ exp (t n) := by
    filter_upwards [eventually_ge_atTop (1:ℕ),scale.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))] with n hn small
    have n1:(1:ℝ)≤n := by exact_mod_cast hn
    have uu := (le_mul_of_one_le_left (abs_nonneg (2*(p n:ℝ)-1)) n1).trans small.le
    have cp:=positive_exact_mass critical (by norm_num [critical]) (by norm_num [critical]) hn
    have H:=central_unregularized_finite hn (p n) uu
    exact ⟨(le_div_iff₀ cp).2 (by simpa only [t,mul_assoc] using H.1),
      (div_le_iff₀ cp).2 (by simpa only [t,mul_assoc] using H.2)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' down up (eventual.mono fun _ h=>h.1)
    (eventual.mono fun _ h=>h.2)

/-- The subwindow of square-root width, now without a regularizer,
whenever the genuine critical mass has an eventual polynomial floor. -/
theorem central_ratio_of_polynomial_floor {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n=>sizeObservationScale n*|2*(p n:ℝ)-1|) atTop (𝓝 0))
    {H:ℝ} (H0:0≤H) (floor:∀ᶠ n:ℕ in atTop,(n:ℝ)^(-H)≤fullVolumeMass critical n) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  let c (n:ℕ):=fullVolumeMass critical n
  let y (n:ℕ):=fullVolumeMass (p n) n
  let h (n:ℕ):=(n:ℝ)^(-H)
  have old := critical_size_flatness scale H0
  have large : Tendsto (fun n:ℕ=> 2*(|y n-c n|/(c n+h n))) atTop (𝓝 0) := by
    simpa only [y,c,h,mul_zero] using old.const_mul 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun n=>norm_nonneg _) _ large
  filter_upwards [floor,eventually_gt_atTop (0:ℕ)] with n bound npos
  have hp : 0<h n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr npos) _
  have cp : 0<c n := hp.trans_le bound
  have den : 0<c n+h n := add_pos cp hp
  change ‖y n/c n-1‖ ≤ 2*(|y n-c n|/(c n+h n))
  rw [Real.norm_eq_abs, div_sub_one cp.ne',abs_div,abs_of_pos cp]
  apply (div_le_iff₀ cp).2
  have w := mul_le_mul_of_nonneg_left (show c n+h n ≤ 2*c n by change h n≤c n at bound;linarith) (abs_nonneg (y n-c n))
  calc |y n-c n| = |y n-c n| *(c n+h n)/(c n+h n) := by field_simp
       _ ≤ |y n-c n| *(2*c n)/(c n+h n) := div_le_div_of_nonneg_right w den.le
       _ = 2*(|y n-c n|/(c n+h n))*c n := by ring

#print axioms central_ratio_of_polynomial_floor

#print axioms positive_exact_mass
#print axioms central_unregularized_finite
#print axioms central_unregularized_ratio
end KiwiLean.R404.Triangular
