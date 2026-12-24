import KiwiLean.R007.GlobalDeficit
/-! An effective comparison on the original integer-partition
ensemble. A fixed relative density error epsilon costs exponentially
little in the actual square-root-valued side parameter. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset Set Real
open scoped ENNReal

def tailRoot:ℝ:=Real.exp (-(Real.log 2)/2)
theorem tailRoot_pos:0<tailRoot:=Real.exp_pos _
theorem tailRoot_lt_one:tailRoot<1:=Real.exp_lt_one_iff.mpr (by linarith [Real.log_pos (by norm_num:1<(2:ℝ))])
theorem half_mode_root (m:ℕ) (hm:0<m) :
    ((modeTilt (2*m) (by omega):ℝ)^m)=tailRoot := by
  rw [modeTilt,expTilt_pow]
  unfold modeScale tailRoot
  congr 1
  push_cast
  field_simp [(Real.log_pos (by norm_num : 1<(2:ℝ))).ne',show (m:ℝ)≠0 by exact_mod_cast hm.ne']
  <;> ring

def middleSides (m:ℕ):Finset ℕ:=Finset.Icc m (3*m)
theorem bad_side_exponential (m:ℕ) (hm:0<m):
    let q:=modeTilt (2*m) (by omega)
    (sideLaw q).real {d|d∉middleSides m}≤2*tailRoot^(m-1)/(1-tailRoot) := by
  intro q
  have E:sideMode q=2*m:=mode_exact _ _ (modeTilt_half _ _)
  have incl:{d:ℕ|d∉middleSides m}⊆{d|sideMode q+m≤d ∨ d+m≤sideMode q}:=by
    intro d hd;change sideMode q+m≤d ∨ d+m≤sideMode q;rw [E]
    change d∉Finset.Icc m (3*m) at hd
    rw [Finset.mem_Icc] at hd
    omega
  have P:(ENNReal.ofReal (q:ℝ))^m=ENNReal.ofReal tailRoot:=by rw [←ENNReal.ofReal_pow q.property.1.le,half_mode_root m hm]
  have F:(ENNReal.ofReal tailRoot)<1:=by simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0<(1:ℝ))).mpr tailRoot_lt_one
  have Z:1-ENNReal.ofReal tailRoot≠0:=ne_of_gt (tsub_pos_of_lt F)
  have K:sideLaw q {d|d∉middleSides m}≤ 2*(ENNReal.ofReal tailRoot)^(m-1)/(1-ENNReal.ofReal tailRoot):=by
    have H:=(measure_mono (μ:=sideLaw q) incl).trans (side_tail_bound q m)
    rwa [pow_mul,P] at H
  have eq:(2*(ENNReal.ofReal tailRoot)^(m-1)/(1-ENNReal.ofReal tailRoot):ℝ≥0∞)≠⊤:=
    ENNReal.div_ne_top (by finiteness) Z
  have B:=ENNReal.toReal_mono eq K
  rw [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_sub_of_le F.le ENNReal.one_ne_top,
    ENNReal.toReal_ofReal tailRoot_pos.le,ENNReal.toReal_one,ENNReal.toReal_ofNat] at B
  exact B

theorem mode_window_deficit (n m:ℕ) (hm:0<m) {ε:ℝ} (he:0<ε) (hs:ε≤1/32) (large:1≤ε*(m:ℝ)):
    let q:=modeTilt (2*m) (by omega)
    (boltzLaw q).real (allCuts n (fun _=>0))-(boltzLaw q).real (allCuts n id)≤
      64*ε*(boltzLaw q).real (allCuts n (fun _=>0))+
        2*tailRoot^(m-1)/(1-tailRoot)+((3*m+1:ℕ):ℝ)*34*Real.exp (-(ε^2)*(m:ℝ)/2) := by
  intro q
  let J:=middleSides m
  have M:0<(m:ℝ):=by exact_mod_cast hm
  let er:=34*Real.exp (-(ε^2)*(m:ℝ)/2)
  have er0:0≤er:=by dsimp [er];positivity
  have cost (d:ℕ) (hd:d∈J):
      0<d ∧ d≤2*(2*m) ∧ ε*(m:ℝ)+1≤(d:ℝ)/16 ∧
        32*(ε*(m:ℝ)+1)/(d:ℝ)≤64*ε ∧
        34*Real.exp (-((ε*(m:ℝ))^2)/(2*((lateSites d).card:ℝ)/4))≤er := by
    obtain ⟨de,up⟩:=Finset.mem_Icc.mp hd
    have d0:0<d:=lt_of_lt_of_le hm de
    have V:(m:ℝ)≤d:=by exact_mod_cast de
    have U:(d:ℝ)≤3*(m:ℝ):=by exact_mod_cast up
    have ld:(lateSites d).card≤d:=by simpa using Finset.card_le_univ (lateSites d)
    have bound:((lateSites d).card:ℝ)≤3*(m:ℝ):=(by exact_mod_cast ld : ((lateSites d).card:ℝ)≤d).trans U
    have pos:0<((lateSites d).card:ℝ):=by exact_mod_cast (show 0<(lateSites d).card by have:=late_half d;omega)
    refine ⟨d0,by omega,?_,?_,?_⟩
    · nlinarith only [V,large,mul_le_mul_of_nonneg_right hs M.le]
    · apply (div_le_iff₀ (by exact_mod_cast d0 : 0<(d:ℝ))).mpr
      nlinarith only [large,mul_le_mul_of_nonneg_left V he.le]
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num:0≤(34:ℝ))
      apply (div_le_iff₀ (by positivity : 0<2*((lateSites d).card:ℝ)/4)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left bound (show 0≤ε^2*(m:ℝ) by positivity),sq_nonneg (ε*(m:ℝ))]
  have H:=finite_global_deficit n (2*m) (by omega) (ε*(m:ℝ)) (64*ε) er (by positivity) (by positivity) er0 J cost
  have card:J.card≤3*m+1:=by
    change (Finset.Icc m (3*m)).card≤_;rw [Nat.card_Icc];omega
  have G:=add_le_add (add_le_add (le_refl (64*ε*(boltzLaw q).real (allCuts n (fun _=>0)))) (bad_side_exponential m hm))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card:(J.card:ℝ)≤(3*m+1:ℕ)) er0)
  exact H.trans (G.trans_eq (by dsimp only [er];ring))
#print axioms bad_side_exponential
#print axioms mode_window_deficit
end KiwiLean.R007.Switch
