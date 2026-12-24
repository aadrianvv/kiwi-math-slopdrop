import KiwiLean.R007.AnyWindowStrongCoupling
import KiwiLean.R007.LocalUniformSampler
/-! An incomplete dyadic packet can be decoded from only its ACTUAL
local Gaussian cells and one fresh uniform. No auxiliary Brownian cells
past an early/terminal boundary are ever read from the ambient white
sheet. One sampler works on every standard or nonstandard externally
marked probability space and all even moment orders simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R007.BlockFourier KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory
def windowRates {n:ℕ}(h:ℕ→ℝ)(hp:∀i,0<h i):Fin n→unitInterval:=fun i=>expSuccess (h i.val) (hp _)
def windowVars (h:ℕ→ℝ)(hp:∀i,0<h i):ℕ→NNReal:=fun i=>letterVariance (expSuccess (h i) (hp _)) (h i)
theorem local_padded_sampler (n:ℕ)(hn:0<n)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1):
    ∃sample:(Fin n→ℝ)→unitInterval→((Fin n→ℕ)×ℝ),
    Measurable (Function.uncurry sample) ∧
    ∀{Ω:Type} [MeasurableSpace Ω] (P:Measure Ω) [IsProbabilityMeasure P]
      (g:Ω→Fin n→ℝ)(_G:MeasurePreserving g P (normalCells (windowVars h hp) n)),
      let Q:=P.prod (volume:Measure unitInterval)
      let out:=fun z:Ω×unitInterval=>sample (g z.1) z.2
      MeasurePreserving (fun z=>(out z).1) Q (blockLaw (windowRates h hp)) ∧
      (∀ᵐz ∂Q, 0≤(out z).2 ∧ ∀t≤n, |pref (observedError h hp (out z).1 (g z.1)) t|≤(out z).2) ∧
      ∀p:ℕ,96≤p→Even p→Integrable (fun z=>(out z).2^p) Q ∧
         (∫z,(out z).2^p ∂Q)≤slabC p*((2*(n:ℝ))^((1/2:ℝ)-1/192))^p:=by
  let j:=windowLevel n;let m:=chunkCount j;let l:=chunkLength j
  let H:=windowScale n h
  have P0(i:ℕ):0<H i:=scale_pos hp i
  have dim:m*l=fullLength j:=(true_dyadic_shapes j).1
  have nd:n≤m*l:=((padded_shape hn).1).trans_eq dim.symm
  obtain ⟨μ,pμ,GX,WN,price⟩:=dyadic_original_path j H P0 (fun i _=>scale_cap cap i)
  let _:IsProbabilityMeasure μ:=pμ
  let g0:=fun z:Fin m→CellRow l=>keepPrefix nd (normalPath z)
  let x0:=fun z:Fin m→CellRow l=>keepPrefix nd (originalPath z)
  let f0:=fun z:Fin m→CellRow l=>runAbs (physicalCellError H P0 z) (m*l)
  let p:=windowRates (n:=n) h hp
  let v:=windowVars h hp
  have smallNormal:MeasurePreserving g0 μ (normalCells v n):=(true_kept_normal nd h hp).comp WN
  have smallOriginal:MeasurePreserving x0 μ (blockLaw p):=(true_kept_geom nd h hp).comp GX
  have mf:Measurable f0:=(runAbs_meas _).comp (Measurable.of_eval (physical_path_meas H P0))
  obtain ⟨S,ms,law⟩:=sample_given_statistic μ g0 smallNormal.measurable
  let f:=fun (v:Fin n→ℝ)(u:unitInterval)=>(x0 (S v u),f0 (S v u))
  refine ⟨f,(smallOriginal.measurable.comp ms).prodMk (mf.comp ms),?_⟩
  intro Ω _ P _ g SG Q out
  have same:MeasurePreserving g P (μ.map g0):=by rw [smallNormal.map_eq];exact SG
  obtain ⟨M,Y⟩:=law P g same
  refine ⟨smallOriginal.comp M,?_,?_⟩
  · filter_upwards [Y] with ω eq
    let z:=S (g ω.1) ω.2
    have G:g0 z=g ω.1:=eq
    change 0≤f0 z ∧ ∀t≤n,|pref (observedError h hp (x0 z) (g ω.1)) t|≤f0 z
    refine ⟨runAbs_nonneg _ _,?_⟩
    intro t ht;rw [←G]
    have E:pref (observedError h hp (x0 z) (g0 z)) t=pref (physicalCellError H P0 z) t:=
      kept_prefix_error nd h hp (originalPath z) (normalPath z) t ht
    rw [E];exact pref_le_runAbs _ (ht.trans nd)
  · intro r large ev
    have E:=price r large ev
    have C:(∫z,(out z).2^r ∂Q)=(∫z,(f0 z)^r ∂μ):=
      M.hasLaw.integral_comp (f:=fun z=>(f0 z)^r) (mf.pow_const r).aestronglyMeasurable
    have cp:0≤slabC r:=by dsimp only [slabC];positivity [slabB_nonneg r]
    have L:(fullLength j:ℝ)≤2*(n:ℝ):=by exact_mod_cast (padded_shape hn).2
    exact ⟨M.hasLaw.integrable_comp (f:=fun z=>(f0 z)^r) E.1,C.trans_le (E.2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) L (by norm_num)) r) cp))⟩
#print axioms local_padded_sampler
end KiwiLean.R007.BlockApprox
