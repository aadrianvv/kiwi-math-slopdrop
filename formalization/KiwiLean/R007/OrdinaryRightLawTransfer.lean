import KiwiLean.R007.OrdinaryMacroReplacement
import KiwiLean.R007.OrdinaryPermanentExitStrip
import KiwiLean.R007.OrdinaryJointSignTransfer
/-! Change all true macroscopic geometric tests to their thermal white
tests on one coupled experiment, even in intersection with an arbitrary
other dependent event (e.g. entrance acceptance). Error is relative to
the retained wall mass, uniformly over thresholds and all finite meshes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

theorem true_macro_threshold_transport {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a ε:ℝ}(a0:0<a)(a1:a≤1)(ep:0<ε):
    ∀ᶠ m:ℕ in atTop,∀(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)
    {ι:Type}[Countable ι]{T:ℝ}(t h:ι→ℝ)(_T1:1≤T)(_length:log ((m:ℝ)+1)≤T)
    (_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤h i)
    {I:Type}[Countable I](s:Finset I)(_non:s.Nonempty)(K:I→ℕ)(_inRange:∀i,a*((m:ℝ)+1)≤K i)
    (b:I→ℝ)(B:Set (PermanentSample Ω m)),
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=(((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    let X:=fun i z=>-lowGap M (permanentGibbsPair J hm mp lim z) (K i)/(sqrt 2*sqrt ((m:ℝ)+1))-b i
    let Y:=fun i z=>-permanentNormalCut J M (K i) z-b i
    abs (Q.real (B∩{z|∀i∈s,0≤X i z})-Q.real (B∩{z|∀i∈s,0≤Y i z}))≤ε*P.real A:=by
  let δ:=ε*macroReserveFloor a/4
  have ap:0<macroReserveFloor a:=by unfold macroReserveFloor;positivity
  have dp:0<δ:=div_pos (mul_pos ep ap) (by norm_num)
  have half:=half_pos ep
  have cutoff:=permanent_macro_replacement J law dp half
  have nlim:Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have G₁:=nlim.eventually_ge_atTop (8/a)
  have G₂:=nlim.eventually_gt_atTop (4/(a/8)^2)
  filter_upwards [cutoff,G₁,G₂] with m S big late
  intro hm M mp lim ι _ T t h T1 length times levels I _ s non K inRange b B A Q X Y
  have q:0<(a/8)^2:=by positivity
  have big':8≤a*((m:ℝ)+1):=by
    linarith only [(div_le_iff₀ a0).mp big,a0,show (m:ℝ)*a=a*((m:ℝ)+1)-a by ring]
  have late':4<(m:ℝ)*(a/8)^2:=(div_lt_iff₀ q).mp late
  have bound:=S hm mp lim t h T1 length times levels
  have strip:=permanent_right_minimum_strip J law A hm mp lim a0 a1 big' late' s non K inRange b dp.le
  let N:=sqrt ((m:ℝ)+1)
  have np:0<N:=sqrt_pos.mpr (by positivity)
  have two:0<sqrt 2:=sqrt_pos.mpr (by norm_num)
  have D:0<sqrt 2*N:=mul_pos two np
  let F:=permanentGibbsPair J hm mp lim
  have diff(i:I)(z:PermanentSample Ω m):abs (X i z-Y i z)=
      abs (lowGap M (F z) (K i)-permanentThermalRead J M (K i) z)/(sqrt 2*N):=by
    exact normalized_reflected_gap _ _ _ _ _ _ two np
  have bad:{z|∃i∈s,δ < |X i z-Y i z|}⊆{z|∃k:ℕ,δ*N<abs (lowGap M (F z) k-permanentThermalRead J M k z)}:=by
    rintro z ⟨i,_,hi⟩
    rw [diff] at hi
    refine ⟨K i,lt_of_le_of_lt ?_ ((lt_div_iff₀ D).mp hi)⟩
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left np.le Real.one_lt_sqrt_two.le) dp.le
  have err:=price_simultaneous_sign_replacement Q s non X Y B dp.le
    ((measureReal_mono bad (measure_ne_top Q _)).trans bound) strip
  apply err.trans
  have w:2*δ/macroReserveFloor a=ε/2:=by unfold δ;field_simp [ap.ne'];ring
  rw [w]
  dsimp only [A]
  exact le_of_eq (by ring)
#print axioms true_macro_threshold_transport
end KiwiLean.R007.Gaussian
