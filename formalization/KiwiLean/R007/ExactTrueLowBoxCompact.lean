import KiwiLean.R007.ExactLowWingBoxFloor
/-! Final low-box input for the exact double-size lower bridge.
For any macroscopic early split, the checked true conditional total-area
CLT needs only relative tightness of the *one actual terminal contrast*,
not a new joint weak convergence theorem for individual wing areas. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set Temperature
open scoped ENNReal Topology
def EarlyTerminalTight (M:ℕ→ℝ)(p:∀n,0<M n)(d:ℕ→ℕ):Prop:=
  ∃X:ℝ,0<X ∧ ∀ᶠ n in atTop,(pairLaw (boltzTilt (M n) (p n)) (d n)).real
      (event (d n) ∩ {v|X<rdgap (d n) v/(2*M n)/sqrt ((d n:ℝ)+1)})≤(1/4)*signPrice (p n) (d n)
theorem genuine_low_box_from_contrast (M:ℕ→ℝ)(d:ℕ→ℕ)(p:∀n,0<M n)(large:Tendsto M atTop atTop)
    {b:ℝ}(bp:0<b)(geo:Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b))
    (small:∀ᶠ n in atTop,(d n:ℝ)≤M n)(tight:EarlyTerminalTight M p d):
    ∃R:ℝ,0<R ∧ ∀ᶠ n in atTop,∀lp:0<d n,signPrice (p n) (d n)/2≤
      (earlyLaw (boltzTilt (M n) (p n)) lp).real (lowWingBox (p n) (d n) R):=by
  obtain ⟨B,bpos,area⟩:=actual_area_relative_tail M d p large bp (show 0<(1/4:ℝ) by norm_num) geo
  obtain ⟨X,xp,contrast⟩:=tight
  refine ⟨B+4*X,by positivity,?_⟩
  filter_upwards [large.eventually_ge_atTop 1,small,contrast] with n big dn t lp
  exact low_wing_box_floor (p n) big xp.le lp dn (area n) t
theorem scaled_genuine_low_box (M:ℕ→ℝ)(d:ℕ→ℕ)(p:∀n,0<M n)(large:Tendsto M atTop atTop)
    {b θ:ℝ}(bp:0<b)(tp:0≤θ)(geo:Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b))
    (small:∀ᶠ n in atTop,(d n:ℝ)+1≤M n)(tight:EarlyTerminalTight M p d)
    {c:ℝ}(cp:0<c)(price:∀ᶠ n in atTop,c≤((d n:ℝ)+1)^θ*signPrice (p n) (d n)):
    ∃R:ℝ,0<R ∧ ∃v:ℝ,0<v ∧ ∀ᶠ n in atTop,∀lp:0<d n,v≤(M n)^θ*
       (earlyLaw (boltzTilt (M n) (p n)) lp).real (lowWingBox (p n) (d n) R):=by
  obtain ⟨R,rp,F⟩:=genuine_low_box_from_contrast M d p large bp geo (small.mono fun n h=>by linarith) tight
  refine ⟨R,rp,c/2,half_pos cp,?_⟩; filter_upwards [F,small,price] with n h cap floor lp
  have K:((d n:ℝ)+1)^θ≤(M n)^θ:=rpow_le_rpow (by positivity) cap tp
  have T:((d n:ℝ)+1)^θ*(signPrice (p n) (d n)/2)≤(M n)^θ*
       (earlyLaw (boltzTilt (M n) (p n)) lp).real (lowWingBox (p n) (d n) R):=
    mul_le_mul K (h lp) (div_nonneg measureReal_nonneg (by norm_num)) (rpow_nonneg (p n).le _)
  linarith only[floor,T]
#print axioms scaled_genuine_low_box
end KiwiLean.R007.BlockFourier.MacroBridge
