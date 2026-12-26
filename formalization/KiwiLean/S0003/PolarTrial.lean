import KiwiLean.S0003.PolarProfile

/-! A radial trial potential with controlled angular slope.
The resulting capacity estimate is non-asymptotic. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Polar

variable {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    {ν : Measure Θ} {β j L : ℝ} {J : Θ → ℝ}

omit [MeasurableSpace Θ] in
lemma cap_slice (w : ∀ θ φ, |J θ-J φ| ≤ L * dist θ φ)
    {t : ℝ} (p : 0 ≤ t) (θ φ : Θ) :
    |min (t * J θ) 1 - min (t * J φ) 1| ≤ t * L * dist θ φ := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),←mul_sub,abs_mul,abs_of_nonneg p,mul_assoc]
  exact mul_le_mul_of_nonneg_left (w θ φ) p

omit [PseudoMetricSpace Θ] [MeasurableSpace Θ] in
lemma trial_ray (q : ℝ) (θ : Θ) :
    rayEnergy (fun _ _ => 1) (fun _ _ => q) θ = 1+q^2 := by
  rw [rayEnergy,setIntegral_const,unit_volume,one_smul,one_pow]

def trial (bp : 0 < β) (p : 0 < j) (lp : 0 ≤ L)
    (b : ∀ θ, j ≤ J θ) (c : Continuous J) (m : Integrable J ν)
    (w : ∀ θ φ, |J θ-J φ| ≤ L * dist θ φ) : Profile ν β J where
  v θ t := min (t * J θ) 1
  w _ _ := 1
  q _ _ := L/(β*j)
  continuous := (continuous_snd.mul (c.comp continuous_fst)).min continuous_const
  interior _ _ h := min_eq_right h
  primitive θ s hs := by
    rw [div_mul_cancel₀ _ (p.trans_le (b θ)).ne',min_eq_left hs.2,setIntegral_const,
      Real.volume_real_Icc_of_le hs.1,smul_eq_mul,sub_zero,mul_one]
  radial _ := integrable_const _
  slice t h := ⟨t*L,cap_slice w h⟩
  slope θ s hs ε ep := by
    have H := p.trans_le (b θ)
    have sp := hs.1
    refine Eventually.of_forall fun φ => (cap_slice w (div_nonneg sp.le H.le) θ φ).trans ?_
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    calc
      _ ≤ s / j * L := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left sp.le p (b θ)) lp
      _ = β * s * (L/(β*j)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ep.le) (by positivity)
  square _ := integrable_const _
  finite := by
    simp_rw [trial_ray]
    exact m.mul_const _

theorem capacity_bounds (bp : 0 < β) (p : 0 < j) (lp : 0 ≤ L)
    (b : ∀ θ, j ≤ J θ) (c : Continuous J) (m : Integrable J ν)
    (w : ∀ θ φ, |J θ-J φ| ≤ L * dist θ φ) :
    (∫ θ, J θ ∂ν) ≤ capacity ν β J ∧
    capacity ν β J ≤ (∫ θ, J θ ∂ν) * (1+(L/(β*j))^2) := by
  let P := trial bp p lp b c m w
  have B : ∀ y ∈ range (Profile.energy (ν := ν) (β := β) (J := J)), (∫ θ, J θ ∂ν) ≤ y := by
    rintro _ ⟨Q,rfl⟩
    exact Q.energy_lower (fun θ => p.trans_le (b θ)) m
  have H : P.energy = (∫ θ, J θ ∂ν) * (1+(L/(β*j))^2) := by
    unfold Profile.energy P trial
    simp only [trial_ray,integral_mul_const]
  exact ⟨le_csInf ⟨_,P,rfl⟩ B,(csInf_le ⟨_,B⟩ ⟨P,rfl⟩).trans H.le⟩

end Polar
end KiwiLean.S0003
