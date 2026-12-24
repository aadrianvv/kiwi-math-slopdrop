import KiwiLean.R033.CltGridPrice
import KiwiLean.R033.CltNormalizedFourth
import KiwiLean.R033.CltLift
/-! Pair the entire original coefficient vector (before truncation)
with the entire iid Gaussian vector, at the effective group-sum price.
A measurable per-letter transformation need not admit any pointwise
inverse; regular conditional disintegration retains the original law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory
def markedStat (n:ℕ)(Z:ℝ→ℝ)(v:Fin n→ℝ):ℝ:=groupStatistic n (fun j=>Z (v j))

theorem original_vector_dyadic_coupling (ν ξ:Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (Z:ℝ→ℝ)(rz:MeasurePreserving Z ν ξ) {n K:ℕ} (hn:0<n)(hk:0<K)
    (H:MemLp (fun z:ℝ=>z) 4 ξ) (m1:(∫z,z ∂ξ)=0) (m2:(∫z,z^2 ∂ξ)=1) {C M:ℝ} (C0:0≤C)
    (size:(K:ℝ)^48≤√(n:ℝ)) (bm:(∫z,|z|^3 ∂ξ)+(∫z,|z|^3 ∂gaussianReal 0 1)≤C*(K:ℝ)^24)
    (b4:(∫x,x^4 ∂ξ)≤M*(n:ℝ)):
    ∃Q:Measure ((ℝ×(Fin n→ℝ))×(Fin n→ℝ)),IsProbabilityMeasure Q ∧
       MeasurePreserving (fun z:((ℝ×(Fin n→ℝ))×(Fin n→ℝ))=>z.1.2) Q (Measure.pi (fun _:Fin n=>ν)) ∧
       MeasurePreserving Prod.snd Q (Measure.pi (fun _:Fin n=>gaussianReal 0 1)) ∧
       (∫z,(markedStat n Z z.1.2-groupStatistic n z.2)^2 ∂Q) ≤
          (1+9*(M+3+(∫x,x^4 ∂gaussianReal 0 1))+6*((4/3:ℝ)*C+3))/(K:ℝ)^2:=by
  let G:=gaussianReal 0 1
  let V:=Measure.pi fun _:Fin n=>ν
  let W:=Measure.pi fun _:Fin n=>G
  let u:=quantVal (normalizedSum ξ n)
  let v:=quantVal G
  let f:=markedStat n Z
  let g:=groupStatistic n
  have P:MeasurePreserving f V (normalizedSum ξ n):=(coordinate_group_law ξ n).comp
      (measurePreserving_pi (fun _:Fin n=>ν) (fun _=>ξ) (fun _=>rz))
  have L:MeasurePreserving g W G:=by
    have H':=coordinate_group_law G n
    rw [gaussian_normalizedSum hn] at H'
    exact H'
  obtain ⟨Q,hQ,eQ,pQ,qQ,J⟩:=KiwiLean.R007.BlockFourier.lift_both_real_statistics quantUniform V W u v f g
    (quant_meas _) (quant_meas _) P.measurable L.measurable
    ((quantile_law _).map_eq.trans P.map_eq.symm) ((quantile_law _).map_eq.trans L.map_eq.symm)
  obtain ⟨N4,B4⟩:=normalized_fourth ξ hn H m1 m2
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have pn:(∫x,x^4 ∂normalizedSum ξ n)+(∫x,x^4 ∂G)≤M+3+(∫x,x^4 ∂G):=by
    have E:=(div_le_iff₀ np).2 b4
    linarith
  have h3:MemLp (fun z:ℝ=>z) (3:ℕ) ξ:=H.mono_exponent (by norm_num)
  have i3:Integrable (fun z:ℝ=>|z|^3) ξ:=by simpa only [Real.norm_eq_abs] using h3.integrable_norm_pow'
  have n4:Integrable (fun z:ℝ=>z^4) (normalizedSum ξ n):=by
    simpa only [Real.norm_eq_abs,(show Even (4:ℕ) by decide).pow_abs] using N4.integrable_norm_pow' (p:=4)
  have B:=iid_dyadic_quantile ξ hn hk (H.mono_exponent (by norm_num)) i3 m1 m2 C0 size bm
    (N4.mono_exponent (by norm_num)) n4 pn
  let h:=fun t:ℝ=>(u t-v t)^2
  have mh:Measurable h:=((quant_meas _).sub (quant_meas _)).pow_const _
  refine ⟨Q,hQ,pQ,qQ,?_⟩
  calc _ = ∫z,h z.1.1 ∂Q:=by apply integral_congr_ae;filter_upwards [J] with z H';exact congrArg₂ (fun a b:ℝ=>(a-b)^2) H'.1 H'.2
       _ = ∫w,h w ∂quantUniform:=by
         have m:=integral_map eQ.measurable.aemeasurable (μ:=Q) (f:=h) mh.aestronglyMeasurable
         rw [eQ.map_eq] at m
         exact m.symm
       _ ≤ _ :=B
#print axioms original_vector_dyadic_coupling
end KiwiLean.R033
