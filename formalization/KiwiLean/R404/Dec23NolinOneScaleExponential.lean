import KiwiLean.R404.Dec23NolinIndependentSlabs
/-! An actual one-scale measurement forces an exponential tail for all
larger rectangles under the same Bernoulli parameter. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm

private def levels (n:ℕ):ℕ→ℕ
  | 0 => n
  | j+1 => 2*levels n j+1

private theorem levels_pos {n:ℕ}(hn:0<n)(j:ℕ):0<levels n j := by
  induction j with
  | zero => exact hn
  | succ j ih => simp only [levels];omega

private theorem levels_add (n j:ℕ):levels n j + 1 = (n+1)*2^j := by
  induction j with
  | zero => simp [levels]
  | succ j ih =>
    simp only [levels,pow_succ]
    nlinarith only [ih]

private theorem dyadic_easy_bound (p:Icc (0:ℝ) 1) {n:ℕ}(hn:0<n)
    (seed:81*easyCross p n≤exp (-1))(j:ℕ):
    81*easyCross p (levels n j)≤exp (-((2:ℝ)^j)) := by
  induction j with
  | zero => simpa only [levels,pow_zero] using seed
  | succ j ih =>
    let k:=levels n j
    have kp:0<k:=levels_pos hn j
    have a:=easy_cross_square p kp (m:=2*k+1) le_rfl (by omega)
    have nonneg:0≤81*easyCross p k:=mul_nonneg (by norm_num) measureReal_nonneg
    have b: (81*easyCross p k)^2≤exp (-((2:ℝ)^j))^2:=by
      exact pow_le_pow_left₀ nonneg ih 2
    have identity: exp (-((2:ℝ)^j))^2=exp (-((2:ℝ)^(j+1))) := by
      rw [pow_two,←exp_add,pow_succ]
      congr 1
      ring
    change 81*easyCross p (2*k+1)≤_
    rw [←identity]
    nlinarith only [a,b]

/-- Every m ≥ n, not just a dyadic sequence. The constants are
absolute and no independence of crossing events at overlapping scales is used. -/
theorem exponential_above_small_easy (p:Icc (0:ℝ) 1) {n m:ℕ}(hn:0<n)(hm:n≤m)
    (seed:81*easyCross p n≤exp (-1)):
    easyCross p m ≤ exp (-(m:ℝ)/(2*((n:ℝ)+1))) := by
  have den:0<(n:ℝ)+1:=by positivity
  have ratio:1≤((m:ℝ)+1)/((n:ℝ)+1):=by
    apply (le_div_iff₀ den).mpr
    have he:(n:ℝ)≤m:=by exact_mod_cast hm
    linarith
  obtain ⟨j,lo,hi⟩:=exists_nat_pow_near ratio (by norm_num : (1:ℝ)<2)
  let k:=levels n j
  have hp:0<k:=levels_pos hn j
  have hk:((k:ℝ)+1)=((n:ℝ)+1)*(2:ℝ)^j:=by exact_mod_cast levels_add n j
  have h₁:= (le_div_iff₀ den).mp lo
  have h₂:= (div_lt_iff₀ den).mp hi
  rw [pow_succ] at h₂
  have km:k≤m:=by exact_mod_cast (show (k:ℝ)≤m by nlinarith only [h₁,hk])
  have mk:m≤2*k+1:=by exact_mod_cast (show (m:ℝ)≤2*(k:ℝ)+1 by nlinarith only [h₂,hk])
  have hgt:2*m≤6*k:=by omega
  have cropped:easyCross p m ≤ 9*easyCross p k:=
    (measureReal_mono (μ:=siteLaw p) (RectPivotal.crop_horizontal hp km hgt) (measure_ne_top _ _)).trans (by
      convert tall_crossing_bound p hp 4 0 0 using 1 ; norm_num)
  have old:=dyadic_easy_bound p hn seed j
  change 81*easyCross p k≤_ at old
  have pos:0≤easyCross p k:=measureReal_nonneg
  apply (show easyCross p m ≤exp (-((2:ℝ)^j)) by linarith only [cropped,old,pos]).trans
  apply exp_le_exp.mpr
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) den)).mpr
  nlinarith only [h₂]

#print axioms dyadic_easy_bound
#print axioms exponential_above_small_easy
end KiwiLean.R404.Triangular.Nolin