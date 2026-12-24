import KiwiLean.R007.DiffuseSuccessRatio
import KiwiLean.R007.ExponentialRounding
/-! Full tilt window: standardized weighted geometric coordinates
can satisfy uniform moment and diffuseness estimates even when their
success probability decays to zero like 1/M. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

theorem single_ratio_variance (p:unitInterval) (w:ℝ):
    w^2*geoVar p=(w/(p:ℝ))^2*(1-(p:ℝ)):=by unfold geoVar;rw [div_pow];ring

theorem ratio_variance_bounds {d:ℕ} (p:Fin d→unitInterval) (w:Fin d→ℝ) {a B ρ:ℝ}
    (ha:0≤a) (hr:0≤ρ) (hrf:∀i,ρ≤1-(p i:ℝ)) (hl:∀i,a≤w i/(p i:ℝ))
    (hu:∀i,w i/(p i:ℝ)≤B):
    (d:ℝ)*(a^2*ρ) ≤ rowVariance p w ∧ rowVariance p w ≤ (d:ℝ)*B^2 := by
  constructor
  · calc _=∑_i:Fin d,a^2*ρ:=by simp
         _≤_:=sum_le_sum fun i _=>by
           rw [single_ratio_variance]
           exact mul_le_mul (pow_le_pow_left₀ ha (hl i) 2) (hrf i) hr (sq_nonneg _)
  · calc
      _ ≤ ∑_i:Fin d,B^2 := by
        apply sum_le_sum;intro i _
        rw [single_ratio_variance]
        exact (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self 1 (p i).property.1)).trans
          (pow_le_pow_left₀ (ha.trans (hl i)) (hu i) 2)
      _ = _ := by simp

theorem bounded_ratio_rows {d:ℕ→ℕ} (Hd:∀n,0<d n) (hdn:Tendsto d atTop atTop)
    (p:∀j,Fin (d j)→unitInterval) (hn:∀j i,p j i≠0) (w:∀j,Fin (d j)→ℝ)
    {a B ρ:ℝ} (ha:0<a) (hB:0≤B) (hr:0<ρ) (hrf:∀j i,ρ≤1-(p j i:ℝ))
    (hl:∀j i,a≤w j i/(p j i:ℝ)) (hu:∀j i,w j i/(p j i:ℝ)≤B) (t:ℝ):
    Tendsto (fun j=>∫x,phase (t*centeredStatistic (p j)
      (fun i=>w j i/Real.sqrt (rowVariance (p j) (w j))) x) ∂blockLaw (p j))
      atTop (𝓝 (Real.exp (-(t^2/2)):ℂ)) := by
  let L(j:ℕ):ℝ:=(d j:ℝ)*(a^2*ρ)
  have Lp j:0<L j:=mul_pos (by exact_mod_cast Hd j) (by positivity)
  have low j:L j≤rowVariance (p j) (w j):=(ratio_variance_bounds _ _ ha.le hr.le (hrf j) (hl j) (hu j)).1
  have P j:0<rowVariance (p j) (w j):=(Lp j).trans_le (low j)
  apply diffuse_ratio_clt p hn _ (fun j=>B/Real.sqrt (L j)) hr hrf
  · exact fun _=>div_nonneg hB (Real.sqrt_nonneg _)
  · intro j i
    have pi:=geoP_pos _ (hn j i)
    have w0:0≤w j i:=by simpa using (le_div_iff₀ pi).mp (ha.le.trans (hl j i))
    rw [abs_of_nonneg (div_nonneg w0 (Real.sqrt_nonneg _)),show (w j i / Real.sqrt (rowVariance (p j) (w j)))/(p j i:ℝ) = (w j i/(p j i:ℝ))/Real.sqrt (rowVariance (p j) (w j)) by ring]
    exact div_le_div₀ hB (hu j i) (Real.sqrt_pos.mpr (Lp j)) (Real.sqrt_le_sqrt (low j))
  · apply tendsto_const_nhds.div_atTop
    exact Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp hdn).atTop_mul_const (by positivity : 0<a^2*ρ))
  · exact fun j=>rowVariance_normalized (p j) (w j) (P j)

theorem weight_to_success_bounds (h:ℝ) (hh:0<h) {B:ℝ} (hB:h≤B) :
    1 ≤ h/(expSuccess h hh:ℝ) ∧ h/(expSuccess h hh:ℝ) ≤ Real.exp B := by
  let r:=Real.exp (-h)
  have rp:0<r:=Real.exp_pos _
  have rl:r<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  change 1≤h/(1-r) ∧ h/(1-r)≤Real.exp B
  constructor
  · apply (one_le_div (sub_pos.mpr rl)).mpr
    have H:=Real.add_one_le_exp (-h)
    dsimp [r];linarith
  · apply le_trans _ (Real.exp_le_exp.mpr hB)
    apply (div_le_iff₀ (sub_pos.mpr rl)).mpr
    have E:Real.exp h*r=1:=by dsimp [r];rw [←Real.exp_add];simp
    nlinarith only [Real.add_one_le_exp h,E]

#print axioms bounded_ratio_rows
end KiwiLean.R007.BlockFourier
