import KiwiLean.R404.Dec23GPSMatchedOwners
import KiwiLean.R404.Dec23GPSWrongParentBudget

/-! No null-contact or boundary disjointness prior: Hausdorff matching in
the true *unmarked* simply-connected patches, positive limiting area of
one macroscopic child, and the original critical one-arm upper bounds
force uniqueness of its whole-piece parent almost surely. -/
noncomputable section
open Real Set Filter Metric MeasureTheory Function
open scoped ENNReal Classical Topology BigOperators
namespace KiwiLean.R404.Triangular.GPSOwner
open RecordCross Pivotal

private theorem crowd_integrable (p:Icc (0:ℝ) 1) (W:Finset Site) (s t:ℕ):
    Integrable (crowdCount W s t) (siteLaw p):=
  integrable_finsetSum W fun z _=>(integrable_const 1).indicator ((meas_crowd_origin s t).preimage (measurePreserving_shiftConfig p z).measurable)

private theorem crowd_nonneg (W:Finset Site) (s t:ℕ) (w:Config):0≤crowdCount W s t w:=
  Finset.sum_nonneg fun _ _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _

/-- Only the *marginal* site law of each raw mesh is used for all price
bounds, so this applies on a joint Skorohod realization of critical
environments, pivot fields and unmarked cluster pieces. -/
theorem wrong_parent_mass_zero {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (raw:ℕ→Ω→Config) (law:∀n,MeasurePreserving (raw n) μ (siteLaw critical))
    (W:ℕ→Finset Site) (R:ℕ→ℝ) (rp:∀ᶠ n in atTop,0<R n)
    (C:ℕ→Ω→Finset Site) (a:Ω→Piece) (P:Ω→Bool→Piece) (bad:Set Ω) (mb:MeasurableSet bad)
    (matched:∀ᵐ w ∂μ,w∈bad→Nonempty (MatchedOwners R W (fun n=>raw n w) (fun n=>C n w) (a w) (P w)))
    (both:∀w∈bad,∀j,a w≤P w j)
    {ρ:ℝ} (wide:∀w∈bad,∃x∈a w,∃y∈a w,2*ρ<dist x y)
    (mass:Ω→ℝ≥0∞) (mm:Measurable mass) (positive:∀w∈bad,0<mass w)
    (lim:∀ᵐ w ∂μ,Tendsto (fun n=>ENNReal.ofReal ((R n)^(-volumeExponent)*((C n w).card:ℝ))) atTop (𝓝 (mass w)))
    {A K:ℝ} (frame:∀ᶠ n in atTop,(W n).card/(R n)^2≤A) (k0:0≤K)
    (b:ℕ→ℝ) (bp:∀k,0<b k) (bv:Tendsto b atTop (𝓝 0)) (s t:ℕ→ℕ→ℕ)
    (scale:∀k,∃e>0,∀ᶠ n in atTop,2≤s k n ∧ s k n≤t k n ∧ e≤((s k n-1:ℕ):ℝ)/R n ∧ (t k n:ℝ)/R n≤ρ ∧
        (t k n:ℝ)≤2*(b k*R n) ∧ (s k n:ℝ)≤2*(b k)^3*R n ∧ b k*R n≤16*(t k n:ℝ))
    (one:∀k,∀ᶠ n in atTop,ArmPower critical (b k*R n) K):μ bad=0:=by
  let Z (k n:ℕ) (v:Config):=ENNReal.ofReal ((R n)^(-volumeExponent)*crowdCount (W n) (s k n) (t k n) v)
  have mz (k n:ℕ):Measurable (Z k n):=ENNReal.measurable_ofReal.comp (measurable_const.mul (crowd_meas _ _ _))
  let D:=A*(K^3*1024^armExponent)
  apply KiwiLean.R404.GPSOwner.wrong_parent_null μ bad mb mass mm positive _ lim
    (fun k n w=>Z k n (raw n w)) (fun k n=>(mz k n).comp (law n).measurable) ?_
    (fun k=>ENNReal.ofReal (D*(b k)^armExponent)) ?_ ?_
  · intro k
    obtain ⟨e,ep,hg⟩:=scale k
    filter_upwards [matched] with w H hbad
    obtain ⟨S⟩:=H hbad
    have H':=eventual_population S rp (both _ hbad) ep (wide _ hbad) (hg.mono (fun _ z=>⟨by omega,z.2.1,z.2.2.1,z.2.2.2.1⟩))
    filter_upwards [rp,H'] with n pos paid
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left paid (Real.rpow_nonneg pos.le _))
  · have V:=bv.rpow_const_nhds_zero (show 0<armExponent by norm_num [armExponent])
    simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul V : Tendsto (fun k=>D*(b k)^armExponent) atTop (𝓝 (D*0)))
  · intro k
    obtain ⟨_,_,hg⟩:=scale k
    filter_upwards [one k,hg,frame,rp] with n arms h cnt pos
    have fac:0≤(R n)^(-volumeExponent):=Real.rpow_nonneg pos.le _
    have bound:=normalized_crowd_mean pos (bp k) arms h.1 h.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 (W n)
    rw [(law n).lintegral_comp (mz k n)]
    change (∫⁻ v,ENNReal.ofReal ((R n)^(-volumeExponent)*crowdCount _ _ _ v) ∂siteLaw critical)≤_
    rw [←ofReal_integral_eq_lintegral_ofReal ((crowd_integrable critical _ _ _).const_mul _) (Eventually.of_forall (fun v=>mul_nonneg fac (crowd_nonneg _ _ _ v))),integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cnt (by positivity)) (Real.rpow_nonneg (bp k).le _)))

#print axioms wrong_parent_mass_zero
end KiwiLean.R404.Triangular.GPSOwner
