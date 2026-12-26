import KiwiLean.R007.ExactConditionalUniformCap
import KiwiLean.R007.ExactCentralRareAreaPair
import KiwiLean.R007.ExactBandFromModal
import KiwiLean.R007.ExactObservableMixture
import KiwiLean.R007.ExactPooledSideTail

/-! The original all-cuts, two-adjacent-areas numerator has its full
leading coefficient once the ordinary (no area conditioning) sign
coefficient is given at the sole modal side ratio log 2. No second
hypothesis about noncentral Gibbs probabilities is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology

def OrdinaryModalSharp (θ c:ℝ):Prop:=∀(M:ℕ→ℝ)(p:∀n,0<M n)(d:ℕ→ℕ),Tendsto M atTop atTop→
    Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b)→
    Tendsto (fun n=>(M n)^θ*signPrice (p n) (d n)) atTop (𝓝 c)

theorem inside_macro_iff {M:ℝ}(p:0<M)(ε:ℝ)(d:ℕ):
    d∈(offMacro ε M)ᶜ ↔ |(d:ℝ)/M-b|<ε:=by
  change ¬ ε*M≤|(d:ℝ)-M*log 2| ↔ _
  have E:(d:ℝ)/M-b=((d:ℝ)-M*log 2)/M:=by unfold b;field_simp [p.ne']
  rw [E,abs_div,abs_of_pos p,div_lt_iff₀ p,not_le]

theorem genuine_pooled_numerator {θ c:ℝ}(cp:0<c)(ordinary:OrdinaryModalSharp θ c):
    Tendsto (fun n=>(temperature n)^θ*originalScale n*twoAll (originalTilt n) n)
      atTop (𝓝 ((2*c)*normalizerPrice)):=by
  classical
  let M:=temperature
  let S:=originalScale
  let e:=fun n d=>signPrice (temperature_pos n) d
  let w:=fun n=>(M n)^θ*S n
  let h:=fun n d=>jointAtom (temperature_pos n) d n+jointAtom (temperature_pos n) d (n+1)
  have bp:0<b:=Real.log_pos (by norm_num)
  obtain ⟨δ,dp,bd⟩:=bounded_in_modal_band (fun n d=>(d:ℝ)/M n) (fun n d=>(M n)^θ*e n d) b c
    (fun s j sl jl=>ordinary (fun n=>M (s n)) (fun n=>temperature_pos _) j (temperature_large.comp sl) jl)
  let ε:=min δ (b/2)
  have ep:0<ε:=lt_min dp (half_pos bp)
  let J:=fun n=>(offMacro ε (M n))ᶜ
  let F:=fun n=>(J n).indicator (fun d=>w n*h n d)
  have wn(n:ℕ):0≤w n:=mul_nonneg (Real.rpow_nonneg (temperature_pos _).le _) (scale_pos_of_integer _).le
  have hh(n d:ℕ):0≤h n d:=add_nonneg measureReal_nonneg measureReal_nonneg
  have nn(n d:ℕ):0≤F n d:=by
    by_cases yes:d∈J n
    · simpa only [F,indicator_of_mem yes] using mul_nonneg (wn n) (hh n d)
    · simp [F,indicator_of_notMem yes]
  obtain ⟨A,ap,cap⟩:=macroscopic_rare_pair_cap temperature temperature_pos temperature_large bp
  have fb:∀ᶠ n in atTop,∀d:ℕ,F n d≤A*(c+1):=by
    filter_upwards [bd,cap] with n hn cn
    intro d
    by_cases yes:d∈J n
    · have R:|(d:ℝ)/M n-b|<ε:=(inside_macro_iff (temperature_pos n) ε d).mp yes
      have low:b/2*M n<d:=(lt_div_iff₀ (temperature_pos n)).mp (by linarith only[(abs_lt.mp R).1,(min_le_right δ (b/2)),show ε=min δ (b/2) from rfl])
      have B:=hn d (R.trans_le (min_le_left ..))
      rw [show F n d=w n*h n d from indicator_of_mem yes _]
      calc _ = (M n)^θ*(S n*h n d):=mul_assoc _ _ _
           _ ≤ (M n)^θ*(A*e n d):=mul_le_mul_of_nonneg_left (cn d low n) (Real.rpow_nonneg (temperature_pos n).le _)
           _ = A*((M n)^θ*e n d):=by ring
           _ ≤ _:=mul_le_mul_of_nonneg_left B ap.le
    · rw [show F n d=0 from indicator_of_notMem yes _];positivity
  have fc (x:ℝ):Tendsto (fun n=>F n (indexedSide (M n) x)) atTop (𝓝 (2*c*conditionalPrice x)):=by
    let d:=fun n=>indexedSide (M n) x
    have L:=indexedSide_loc temperature temperature_pos temperature_large x
    have R:=macroscopic_side_of_loc temperature temperature_pos temperature_large d L
    have E:=ordinary M temperature_pos d temperature_large R
    have T:=actual_central_rare_area_pair d L
    have U:=E.mul T
    rw [show c*(2*conditionalPrice x)=2*c*conditionalPrice x by ring] at U
    apply U.congr'
    filter_upwards [Metric.tendsto_nhds.mp R ε ep] with n inside
    have yes:d n∈J n:=(inside_macro_iff (temperature_pos n) _ _).mpr (by simpa only [Real.dist_eq] using inside)
    change (M n)^θ*e n (d n)*(S n*(h n (d n)/e n (d n)))= F n (d n)
    rw [show F n (d n)=w n*h n (d n) from indicator_of_mem yes _]
    have pos:0<e n (d n):=ENNReal.toReal_pos (all_signs_nonzero _ _) (measure_ne_top _ _)
    dsimp only [w]
    field_simp [pos.ne']
  have G:=central_observable_mixture F (fun x=>2*c*conditionalPrice x) nn fb fc
  have val:(∫x:ℝ,sideDensity x*(2*c*conditionalPrice x))=2*c*normalizerPrice:=by
    unfold normalizerPrice; rw[←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x=>by ring)
  rw[val] at G
  have near:Tendsto (fun n=>w n*twoMarked (originalTilt n) n (J n)) atTop (𝓝 ((2*c)*normalizerPrice)):=by
    apply G.congr
    intro n;rw[originalTilt,two_marked_exact (temperature_pos n),←tsum_mul_left]
    apply tsum_congr;intro d
    by_cases yes:d∈J n
    · simp only[F,indicator_of_mem yes,h];ring
    · simp only[F,indicator_of_notMem yes,mul_zero]
  have T:=near.add (two_mark_negligible ε ep θ)
  rw[add_zero] at T
  apply T.congr
  intro n
  rw [two_all_split _ _ (J n)]
  simp only [J,compl_compl,w,S,M,mul_add]

#print axioms genuine_pooled_numerator
end KiwiLean.R007.BlockFourier.Temperature
