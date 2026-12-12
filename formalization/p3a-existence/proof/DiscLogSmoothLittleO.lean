import DiscLogNormalizedRadius
import EulerLogRoughTail
import SmoothMomentApproximationImpossible

namespace KiwiLean.P3a
open ArithmeticFunction MeasureTheory AddCircle Filter
open scoped BigOperators Topology

theorem normalizedTaylor_rpow_weight (b : ℕ→ℂ) (l r : ℝ) (hr : 0≤r) (hl : 0<l) (n : ℕ) :
    ‖(b n/(l:ℂ))*(r:ℂ)^n‖^2 = (‖b n‖^2*r^(2*n))/l^2 := by
  rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hl.le,
    Complex.norm_real,Real.norm_of_nonneg hr,mul_pow,div_pow,mul_comm 2 n,pow_mul]
  ring

theorem smooth_disc_log_subquadratic {L : ℂ→ℂ} (e : ArithmeticFunction ℤ) (S : Finset ℕ)
    (hS : ∀ p∈S,p.Prime) (M r₀ K D : ℝ) (hM : 0≤M)
    (hB : ∀ n,‖(e n:ℂ)‖≤M) (he : ∀ n,¬n.primeFactors⊆S → e n=0)
    (hdisc : DiscSeries L (fun n => -(complexArithmetic e*reciprocalIndex) n))
    (hcont : ContinuousOn L {z : ℂ | ‖z‖<1})
    (hr₀ : r₀<1) (hK : 0≤K) (hD : 0≤D)
    (hRe : ∀ z, r₀≤‖z‖ → ‖z‖<1 → |(L z).re|≤K+D*Real.log ((1-‖z‖)⁻¹)) :
    ∀ ε : ℝ, 0<ε → ∃ X₀ : ℕ, ∀ X≥X₀,
      (∑ n∈(Finset.Icc 1 X).filter (fun n => n.primeFactors⊆S),
        ‖-(complexArithmetic e*reciprocalIndex) n‖^2) ≤ ε*(Real.log ((X:ℝ)+1))^2 := by
  classical
  by_contra! H
  obtain ⟨c,hc,hc'⟩ := H
  let b (n : ℕ) : ℂ := -(complexArithmetic e*reciprocalIndex) n
  have hb₀ : b 0=0 := by simp [b]
  obtain ⟨B,hB0,hB'⟩ := euler_log_coeff_uniform_bound e S hS M hM he hB
  obtain ⟨C,hC,hRadius⟩ := normalized_disc_test_radius L r₀ K D hr₀ hK hD hRe
  apply smooth_slices_cannot_approximate_bounded_with_fixed_mass (c/8) C (2*C^2)
    (by positivity) hC.le (by positivity)
  intro ε hε
  let β := ε/(8*(C^2+1))
  have hβ : 0<β := by dsimp [β]; positivity
  obtain ⟨L₀,hrough⟩ := euler_log_rough_tail_square e S he β hβ
  let S' := S∪Finset.range (L₀+1)
  refine ⟨S',?_⟩
  intro δ hδ hδ1
  have htendAux : Tendsto (fun X : ℕ => (X:ℝ)+1) atTop atTop := by
    refine Filter.tendsto_atTop.mpr ?_
    intro z
    filter_upwards [Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R:=ℝ)) z] with X hX
    linarith
  have htend : Tendsto (fun X : ℕ => Real.log ((X:ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp htendAux
  obtain ⟨X₀,hX₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend (B/δ+1))
  obtain ⟨X,hXX,hbad⟩ := hc' (max X₀ 1)
  have hX : 1≤X := (le_max_right X₀ _).trans hXX
  have hℓ₀ := hX₀ X ((le_max_left X₀ 1).trans hXX)
  let ℓ := Real.log ((X:ℝ)+1)
  have hℓ : 0<ℓ := by
    have H : (1:ℝ)≤X := by exact_mod_cast hX
    exact Real.log_pos (by linarith)
  have hBδ : B/ℓ≤δ := by
    apply (div_le_iff₀ hℓ).mpr
    have HH : B/δ≤ℓ := le_trans (le_add_of_nonneg_right zero_le_one) hℓ₀
    exact (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp HH)
  obtain ⟨r,hr,hr1,henv,hrmass⟩ := hRadius X hX
  let L' (z : ℂ) := L z/(ℓ:ℂ)
  let b' (n : ℕ) := b n/(ℓ:ℂ)
  let a (n : ℕ) := b' n*(r:ℂ)^n
  have hDisc' : DiscSeries L' b' := hdisc.div_const _
  have hb'₀ : b' 0=0 := by simp [b',hb₀]
  have hEnv' (z : ℂ) (hz : ‖z‖=r) : |(L' z).re|≤C := by
    dsimp [L']
    rw [Complex.div_ofReal_re,abs_div,abs_of_pos hℓ]
    exact (div_le_iff₀ hℓ).mpr (henv z hz)
  let η := Real.sqrt (ε/4)
  have hη : 0<η := Real.sqrt_pos.2 (by positivity)
  obtain ⟨N₀,hApprox⟩ := finite_disc_fourier_approximation hDisc' hb'₀ r hr hr1 η hη
  let N := max X N₀
  let U := Finset.Icc 1 N
  let T := U.filter (fun n => n.primeFactors⊆S')
  have hTU : T⊆U := Finset.filter_subset _ _
  have hT (n : ℕ) (hn : n∈T) : 0<n ∧ n.primeFactors⊆S' :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,(Finset.mem_filter.mp hn).2⟩
  let z (t : AddCircle (1:ℝ)) : ℂ := (r:ℂ)*fourier 1 t
  have hz (t : AddCircle (1:ℝ)) : ‖z t‖=r := by
    change ‖(r:ℂ)*fourier 1 t‖=r
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,fourier_apply,Circle.norm_coe,mul_one]
  have hzC : Continuous z := continuous_const.mul (fourier 1).continuous
  have hLC : Continuous (fun t => L (z t)) :=
    hcont.comp_continuous hzC (fun t => show ‖z t‖<1 by rw [hz]; exact hr1)
  let Y : C(AddCircle (1:ℝ),ℝ) := ⟨fun t => (L' (z t)).re, Complex.continuous_re.comp (hLC.div_const (ℓ:ℂ))⟩
  refine ⟨T,a,Y,hT,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro u
    rw [signedSliceCoeff_norm]
    have hn : ‖a u.2.val‖≤δ := by
      dsimp only [a,b']
      rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hℓ.le,
        Complex.norm_real,Real.norm_of_nonneg hr]
      exact ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr hr1.le)).trans
        (div_le_div_of_nonneg_right (hB' _) hℓ.le)).trans hBδ
    linarith only [hn,hδ]
  · have hsmall : (Finset.Icc 1 X).filter (fun n => n.primeFactors⊆S)⊆T := by
      intro n hn
      obtain ⟨hI,hSₙ⟩ := Finset.mem_filter.mp hn
      obtain ⟨hI₁,hI₂⟩ := Finset.mem_Icc.mp hI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI₁,hI₂.trans (le_max_left X N₀)⟩,
        hSₙ.trans (Finset.subset_union_left)⟩
    rw [signedSliceCoeff_square_mass]
    have hB₀ : (∑ n∈(Finset.Icc 1 X).filter (fun n => n.primeFactors⊆S),‖b n‖^2)/(4*ℓ^2)
        ≤ ∑ n∈T,‖a n‖^2 := by
      rw [Finset.sum_div]
      calc
        _ ≤ ∑ n∈(Finset.Icc 1 X).filter (fun n => n.primeFactors⊆S),‖a n‖^2 := by
          apply Finset.sum_le_sum
          intro n hn
          rw [show ‖a n‖^2=‖b n‖^2*r^(2*n)/ℓ^2 from normalizedTaylor_rpow_weight b ℓ r hr hℓ n]
          rw [←div_div]
          apply div_le_div_of_nonneg_right _ (sq_nonneg ℓ)
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hrmass n (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2) (sq_nonneg _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsmall (fun _ _ _ => sq_nonneg _)
    have hdown : c/4≤(∑ n∈(Finset.Icc 1 X).filter (fun n => n.primeFactors⊆S),‖b n‖^2)/(4*ℓ^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have hh : c*ℓ^2 < ∑ n∈(Finset.Icc 1 X).filter (fun n => n.primeFactors⊆S),‖b n‖^2 := hbad
      nlinarith only [hh]
    linarith only [hdown.trans hB₀]
  · rw [signedSliceCoeff_square_mass]
    have H := discSeries_square_bound hDisc' r C hr hr1 hC.le hEnv' T (fun n hn => (hT n hn).1)
    have He : (∑ n∈T,‖a n‖^2)=∑ n∈T,‖b' n‖^2*r^(2*n) := by
      apply Finset.sum_congr rfl
      intro n hn
      dsimp only [a]
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_pow,mul_comm 2 n,pow_mul]
    rw [He]
    linarith only [H]
  · intro t
    exact hEnv' _ (hz t)
  · change (∫ t,|realDiscSlice T a t-Y t|^2 ∂haarAddCircle)≤ε
    have hApprox' (t : AddCircle (1:ℝ)) : |realDiscSlice U a t-Y t|≤η := by
      simp only [realDiscSlice,signedSlice_fourierValue]
      exact hApprox N (le_max_right X N₀) t
    have H := realDiscSlice_L2_approximation T U hTU (fun n hn => (Finset.mem_Icc.mp hn).1) a Y η hη.le hApprox'
    have Hraw := hrough (U\T) r hr hr1.le N (fun n hn => by
      obtain ⟨hU,hnT⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hU₁,hU₂⟩ := Finset.mem_Icc.mp hU
      exact ⟨hU₁,hU₂,fun h => hnT (Finset.mem_filter.mpr ⟨hU,h⟩)⟩)
    have hnorm (n : ℕ) : ‖a n‖^2=(‖b n‖^2*r^(2*n))/ℓ^2 := normalizedTaylor_rpow_weight b ℓ r hr hℓ n
    have Htail : (∑ n∈U\T,‖a n‖^2)≤β*∑ n∈U,‖a n‖^2 := by
      simp_rw [hnorm,←Finset.sum_div]
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right Hraw (sq_nonneg _)
    have Htot : (∑ n∈U,‖a n‖^2)≤4*C^2 := by
      have H := discSeries_square_bound hDisc' r C hr hr1 hC.le hEnv' U (fun n hn => (Finset.mem_Icc.mp hn).1)
      convert H using 1
      apply Finset.sum_congr rfl
      intro n hn
      dsimp only [a]
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_pow,mul_comm 2 n,pow_mul]
    have HH := H.trans (add_le_add_right (Htail.trans (mul_le_mul_of_nonneg_left Htot hβ.le)) _)
    have Hη : η^2=ε/4 := Real.sq_sqrt (by positivity)
    rw [Hη] at HH
    refine HH.trans ?_
    dsimp [β]
    have hh : ε/(8*(C^2+1))*(4*C^2) ≤ ε/2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith only [hε]
    linarith only [hh]

#print axioms smooth_disc_log_subquadratic
end KiwiLean.P3a
