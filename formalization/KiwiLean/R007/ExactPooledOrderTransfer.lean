import KiwiLean.R007.ExactRelativeSideMixture
/-! Genuine sharp fixed-size order before a leading constant is known.
A uniform two-sided ordinary sign estimate on ONE fixed proportional
neighborhood of the Durfee saddle suffices. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology
def PositiveOrder (f:ℕ→ℝ):Prop:=∃l:ℝ,0<l ∧ ∃u:ℝ,0<u ∧ ∀ᶠ n in atTop,l≤f n ∧ f n≤u
def OrdinaryCoreOrder (θ:ℝ):Prop:=∃ε:ℝ,0<ε ∧ ∃l:ℝ,0<l ∧ ∃u:ℝ,0<u ∧ ∀ᶠ n in atTop,
  ∀d:ℕ, |(d:ℝ)/temperature n-b|<ε→ l≤(temperature n)^θ*trueSign n d ∧ (temperature n)^θ*trueSign n d≤u
def pooledScale (θ:ℝ)(n:ℕ):ℝ:=(temperature n)^θ*originalScale n
theorem pooledScale_pos (θ:ℝ)(n:ℕ):0<pooledScale θ n:=mul_pos (Real.rpow_pos_of_pos (temperature_pos _) _) (scale_pos_of_integer _)

theorem normalized_side_sandwich {θ ε l u:ℝ}(half:ε≤b/2)
    (bounds:∀ᶠ n in atTop,∀d∈innerBand ε n,l≤(temperature n)^θ*trueSign n d ∧ (temperature n)^θ*trueSign n d≤u):
    ∀ᶠ n in atTop,l*relativeMixture ε n≤pooledScale θ n*twoMarked (originalTilt n) n (innerBand ε n) ∧
       pooledScale θ n*twoMarked (originalTilt n) n (innerBand ε n)≤u*relativeMixture ε n:=by
  classical
  obtain ⟨A,ap,cap⟩:=conditionalRatio_cap half
  filter_upwards [bounds,cap] with n hn cn
  let W:=fun d:ℕ=>(sideLaw (originalTilt n)).real {d}
  let Z:=fun d:ℕ=>W d*conditionalRatio ε n d
  let V:=fun d:ℕ=>W d*((innerBand ε n).indicator (rawPair n) d)
  have sw:Summable W:=by simp only[W,sideLaw_atom];exact (sideWeight_summable _).div_const _
  have wn(d:ℕ):0≤W d:=measureReal_nonneg
  have sz:Summable Z:=Summable.of_nonneg_of_le (fun d=>mul_nonneg (wn d) (conditionalRatio_nonneg ..))
     (fun d=>mul_le_mul_of_nonneg_left (cn d) (wn d)) (sw.mul_right A)
  have vn(d:ℕ):0≤V d:=by
    by_cases h:d∈innerBand ε n
    · simpa only[V,indicator_of_mem h] using mul_nonneg (wn d) (rawPair_nonneg n d)
    · simp [V,indicator_of_notMem h]
  have lift(d:ℕ):l*Z d≤pooledScale θ n*V d ∧ pooledScale θ n*V d≤u*Z d:=by
    by_cases h:d∈innerBand ε n
    · have eq:pooledScale θ n*V d=((temperature n)^θ*trueSign n d)*Z d:=by
        dsimp only [V,Z,pooledScale,conditionalRatio];simp only [indicator_of_mem h]
        field_simp [(trueSign_pos n d).ne']
      rw [eq]
      have zp:=mul_nonneg (wn d) (conditionalRatio_nonneg ε n d)
      exact ⟨mul_le_mul_of_nonneg_right (hn d h).1 zp,mul_le_mul_of_nonneg_right (hn d h).2 zp⟩
    · simp [Z,V,conditionalRatio,indicator_of_notMem h]
  have sv:Summable (fun d=>pooledScale θ n*V d):=Summable.of_nonneg_of_le
    (fun d=>mul_nonneg (pooledScale_pos θ n).le (vn d)) (fun d=>(lift d).2) (sz.mul_left u)
  have e:pooledScale θ n*twoMarked (originalTilt n) n (innerBand ε n)=∑'d,pooledScale θ n*V d:=by
    rw [originalTilt,two_marked_exact (temperature_pos n),tsum_mul_left];rfl
  change l*(∑'d,Z d)≤_ ∧ _≤u*(∑'d,Z d)
  rw [e,←tsum_mul_left,←tsum_mul_left]
  exact ⟨(sz.mul_left l).tsum_le_tsum (fun d=>(lift d).1) sv,sv.tsum_le_tsum (fun d=>(lift d).2) (sz.mul_left u)⟩

theorem pooled_order_from_true_ordinary (θ:ℝ)(H:OrdinaryCoreOrder θ):
    PositiveOrder (fun n=>pooledScale θ n*twoAll (originalTilt n) n):=by
  classical
  obtain ⟨δ,dp,l,lp,u,up,B⟩:=H
  let ε:=min δ (b/2)
  have ep:0<ε:=lt_min dp (half_pos (Real.log_pos (by norm_num)))
  have half:ε≤b/2:=min_le_right _ _
  have U:=actual_relative_mixture ep half
  have pos:=SideCLT.normalizer_pos
  have V:=normalized_side_sandwich (θ:=θ) half (B.mono fun n hn d hd=>hn d
      (((inside_macro_iff (temperature_pos n) ε d).mp hd).trans_le (min_le_left _ _)))
  have T:=two_mark_negligible ε ep θ
  refine ⟨l*normalizerPrice,mul_pos lp pos,3*u*normalizerPrice+1,by positivity,?_⟩
  filter_upwards [V,U.eventually (Ioo_mem_nhds (show normalizerPrice<2*normalizerPrice by linarith)
      (show 2*normalizerPrice<3*normalizerPrice by linarith)),T.eventually (Iio_mem_nhds zero_lt_one)] with n v h t
  rw [two_all_split _ _ (innerBand ε n),mul_add]
  have nn:0≤pooledScale θ n*twoMarked (originalTilt n) n ((innerBand ε n)ᶜ):=mul_nonneg (pooledScale_pos θ n).le
    (add_nonneg measureReal_nonneg measureReal_nonneg)
  have tail:pooledScale θ n*twoMarked (originalTilt n) n ((innerBand ε n)ᶜ)<1:=by simpa only[innerBand,compl_compl,pooledScale] using t
  have lB:=mul_le_mul_of_nonneg_left h.1.le lp.le
  have uB:=mul_le_mul_of_nonneg_left h.2.le up.le
  constructor <;> nlinarith only[lB,uB,v.1,v.2,nn,tail]
#print axioms pooled_order_from_true_ordinary
end KiwiLean.R007.BlockFourier.Temperature

