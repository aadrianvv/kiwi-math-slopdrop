import KiwiLean.R007.LocalNoiseTent
import KiwiLean.R007.WhiteLoads
/-! Genuine finite-window position triples read the *same* raw compact
white-noise tent as their stationary counterparts. No exterior noise,
approximate independence or differentiable version is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real

theorem finite_cell_load {h t T:ℝ} (hh:0≤h) (lo:0≤t-h) (hi:t+h≤T) :
    (exp (h/2)+exp (-h/2)) • interior T t-interior T (t+h)-interior T (t-h)=cellLoad t h := by
  let c:=exp (h/2)+exp (-h/2)
  let A:=interior T t;let B:=interior T (t+h);let C:=interior T (t-h)
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (c • A-B) C,Lp.coeFn_sub (c • A) B,Lp.coeFn_smul c A,
    localLoad_ae (Ioc 0 T) measurableSet_Ioc t,localLoad_ae (Ioc 0 T) measurableSet_Ioc (t+h),
    localLoad_ae (Ioc 0 T) measurableSet_Ioc (t-h),cellLoad_ae hh t] with x P Q R S U V W
  change (c • A-B-C) x=_
  rw [P];change (c • A-B) x-C x=_
  rw [Q];change (c • A) x-B x-C x=_
  rw [R];change c*localLoad (Ioc 0 T) _ _ x-localLoad (Ioc 0 T) _ _ x-localLoad (Ioc 0 T) _ _ x=_
  rw [S,U,V,W]
  by_cases hx:x∈Ioc 0 T
  · simp only [Set.indicator_of_mem hx]
    dsimp [c]
    rw [show x-(t+h)=(x-t)-h by ring,show x-(t-h)=(x-t)+h by ring]
    exact cell_weight_exact hh _
  · have far:h≤|x-t|:=by
      rcases not_and_or.mp hx with l|u
      · have ll:x≤0:=le_of_not_gt l
        exact (by linarith :h≤-(x-t)).trans (by simpa only [abs_neg] using le_abs_self (-(x-t)))
      · have uu:T<x:=lt_of_not_ge u
        exact (by linarith :h≤x-t).trans (le_abs_self _)
    simp only [Set.indicator_of_notMem hx,mul_zero,sub_zero,cell_weight_support far]

theorem finite_noise_cell_readout {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) {h t T:ℝ} (hh:0≤h) (lo:0≤t-h) (hi:t+h≤T):
    ⇑(J (cellLoad t h))=ᵐ[P] fun w=>
      (exp (h/2)+exp (-h/2))*J (interior T t) w-J (interior T (t+h)) w-J (interior T (t-h)) w := by
  let c:=exp (h/2)+exp (-h/2)
  let A:=J (interior T t);let B:=J (interior T (t+h));let C:=J (interior T (t-h))
  rw [←finite_cell_load hh lo hi,map_sub,map_sub,map_smul]
  filter_upwards [Lp.coeFn_sub (c • A-B) C,Lp.coeFn_sub (c • A) B,Lp.coeFn_smul c A] with w H E F
  change (c • A-B-C) w=c*A w-B w-C w
  rw [H];change (c • A-B) w-C w=_
  rw [E];change (c • A) w-B w-C w=_
  rw [F];rfl
#print axioms finite_cell_load
#print axioms finite_noise_cell_readout
end KiwiLean.R007.Gaussian
