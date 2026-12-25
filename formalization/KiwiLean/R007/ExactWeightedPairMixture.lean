import KiwiLean.R007.ExactPairSideCoordinates
import Mathlib.MeasureTheory.Integral.Prod
/-! Genuine joint side summation for kernels which need not be uniformly
bounded on the integer lattice. A finite bound at each individual n is
enough for the exact identity. Only the density-weighted joint bills
must have an integrable global envelope in the limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

theorem dequantized_measurable {M:ℝ}(p:0<M):Measurable (dequantized M p):=by
  let s:=sqrt M
  let w:=fun d:ℕ=>(sideLaw (expTilt M p)).real {d}
  let f:=fun x:ℝ=>s*w ⌊x*s⌋₊
  have H:Measurable f:=measurable_const.mul ((measurable_of_countable w).comp (measurable_id.mul_const s).nat_floor)
  exact (H.indicator measurableSet_Ici).comp (measurable_id.add_const (b*s))

theorem bounded_side_sum (q:Tilt)(F:ℕ→ℝ)(non:∀i,0≤F i){B:ℝ}(cap:∀i,F i≤B):
    0≤(∑'i:ℕ,(sideLaw q).real {i}*F i) ∧ (∑'i:ℕ,(sideLaw q).real {i}*F i)≤B:=by
  let w:=fun i:ℕ=>(sideLaw q).real {i}
  obtain ⟨W,W1⟩:=side_atoms_sum q
  have S:Summable (fun i=>w i*F i):=Summable.of_nonneg_of_le
    (fun i=>mul_nonneg measureReal_nonneg (non i)) (fun i=>mul_le_mul_of_nonneg_left (cap i) measureReal_nonneg)
    (W.mul_right B)
  refine ⟨tsum_nonneg (fun i=>mul_nonneg measureReal_nonneg (non i)),?_⟩
  calc _≤∑'i,w i*B:=S.tsum_le_tsum (fun i=>mul_le_mul_of_nonneg_left (cap i) measureReal_nonneg) (W.mul_right B)
       _=B:=by rw [tsum_mul_right];change (∑'i,(sideLaw q).real {i})*B=B;rw [W1,one_mul]

def gridPair {M:ℝ}(p:0<M)(F:ℕ→ℕ→ℝ)(z:ℝ×ℝ):ℝ:=
  dequantized M p z.1*(dequantized M p z.2*F (indexedSide M z.1) (indexedSide M z.2))

theorem gridPair_meas {M:ℝ}(p:0<M)(F:ℕ→ℕ→ℝ):Measurable (gridPair p F):=by
  have H:Measurable (fun z:ℝ×ℝ => (indexedSide M z.1,indexedSide M z.2)):=
    ((indexedSide_meas M).comp measurable_fst).prodMk ((indexedSide_meas M).comp measurable_snd)
  exact ((dequantized_measurable p).comp measurable_fst).mul (((dequantized_measurable p).comp measurable_snd).mul
     ((measurable_of_countable (fun z:ℕ×ℕ=>F z.1 z.2)).comp H))

theorem exact_gridPair {M:ℝ}(p:0<M)(F:ℕ→ℕ→ℝ)(non:∀d e,0≤F d e){B:ℝ}(cap:∀d e,F d e≤B):
    (∫z:ℝ×ℝ,gridPair p F z ∂(volume.prod volume))=
       ∑'d:ℕ,(sideLaw (expTilt M p)).real {d}*(∑'e:ℕ,(sideLaw (expTilt M p)).real {e}*F d e):=by
  let w:=fun d:ℕ=>(sideLaw (expTilt M p)).real {d}
  let H:=fun d:ℕ=>∑'e,w e*F d e
  have HB(d:ℕ):0≤H d ∧ H d≤B:=bounded_side_sum _ (F d) (non d) (cap d)
  have I:Integrable (gridPair p F) (volume.prod volume):=by
    apply (((dequantized_integrable p).mul_prod (dequantized_integrable p)).mul_const B).mono' (gridPair_meas p F).aestronglyMeasurable
    apply ae_of_all;intro z
    unfold gridPair
    rw [Real.norm_of_nonneg (mul_nonneg (dequantized_nonneg p _) (mul_nonneg (dequantized_nonneg p _) (non _ _)))]
    change _≤(dequantized M p z.1*dequantized M p z.2)*B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cap _ _) (dequantized_nonneg p _)) (dequantized_nonneg p _)
  rw [integral_prod _ I]
  apply Eq.trans _ (dequantized_test_integral p H (fun d=>(HB d).1) (fun d=>(HB d).2))
  apply integral_congr_ae;apply ae_of_all;intro x
  change (∫y:ℝ,dequantized M p x*(dequantized M p y*F (indexedSide M x) (indexedSide M y)))=_
  rw [integral_const_mul,dequantized_test_integral p (F (indexedSide M x)) (non _) (cap _)]

theorem joint_weighted_saddle (F:ℕ→ℕ→ℕ→ℝ)(f:ℝ→ℝ→ℝ)(non:∀n d e,0≤F n d e)
    (finite:∀n,∃ B:ℝ,∀d e,F n d e≤B)
    (envelope:ℝ×ℝ→ℝ)(integrable:Integrable envelope (volume.prod volume))
    (major:∀ᶠn in atTop,∀z:ℝ×ℝ,gridPair (temperature_pos n) (F n) z≤envelope z)
    (test:∀x y:ℝ,Tendsto (fun n=>F n (indexedSide (temperature n) x)
        (indexedSide (temperature n) y)) atTop (𝓝 (f x y))):
    Tendsto (fun n=>∑'d:ℕ,(sideLaw (originalTilt n)).real {d}*
       ∑'e:ℕ,(sideLaw (originalTilt n)).real {e}*F n d e) atTop
      (𝓝 (∫z:ℝ×ℝ,sideDensity z.1*(sideDensity z.2*f z.1 z.2) ∂(volume.prod volume))):=by
  have U:Tendsto (fun n=>∫z:ℝ×ℝ,gridPair (temperature_pos n) (F n) z ∂(volume.prod volume))
    atTop (𝓝 (∫z:ℝ×ℝ,sideDensity z.1*(sideDensity z.2*f z.1 z.2) ∂(volume.prod volume))):=by
    apply tendsto_integral_filter_of_dominated_convergence envelope
    · exact .of_forall fun n=>(gridPair_meas ..).aestronglyMeasurable
    · filter_upwards [major] with n hn
      apply ae_of_all;intro z
      unfold gridPair
      rw [Real.norm_of_nonneg (mul_nonneg (dequantized_nonneg (temperature_pos n) _) (mul_nonneg (dequantized_nonneg (temperature_pos n) _) (non n _ _)))]
      exact hn z
    · exact integrable
    · apply ae_of_all;intro z
      exact (dequantized_pointwise temperature temperature_pos temperature_large z.1).mul
        ((dequantized_pointwise temperature temperature_pos temperature_large z.2).mul (test z.1 z.2))
  apply U.congr';filter_upwards with n
  obtain ⟨B,hB⟩:=finite n
  exact exact_gridPair (temperature_pos n) _ (non n) hB

#print axioms joint_weighted_saddle
end KiwiLean.R007.SideCLT
