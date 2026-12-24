import KiwiLean.R007.GenericWindowSampler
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
theorem padded_sampler_at (n j:ℕ)(nd:n≤chunkCount j*chunkLength j)(size:fullLength j≤2*n)
    (h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1):WindowSampler n h hp:=by
  let m:=chunkCount j;let l:=chunkLength j
  let H:=windowScale n h
  have P0(i:ℕ):0<H i:=scale_pos hp i
  obtain ⟨μ,pμ,GX,WN,price⟩:=dyadic_original_path j H P0 (fun i _=>scale_cap cap i)
  let _:IsProbabilityMeasure μ:=pμ
  let g0:=fun z:Fin m→CellRow l=>keepPrefix nd (normalPath z)
  let x0:=fun z:Fin m→CellRow l=>keepPrefix nd (originalPath z)
  let f0:=fun z:Fin m→CellRow l=>runAbs (physicalCellError H P0 z) (m*l)
  have GX':MeasurePreserving x0 μ (blockLaw (windowRates h hp)):=
    (true_kept_geom (n:=n) (d:=m*l) nd h hp).comp GX
  have WN':MeasurePreserving g0 μ (normalCells (windowVars h hp) n):=
    (true_kept_normal (n:=n) (d:=m*l) nd h hp).comp WN
  have mf:Measurable f0:=(runAbs_meas (m*l)).comp
    (Measurable.of_eval (physical_path_meas (m:=m) (l:=l) H P0))
  apply make_window_sampler (n:=n) h hp μ x0 g0 f0 GX' WN' mf
  · intro z; refine ⟨runAbs_nonneg _ _,?_⟩
    intro t ht
    have eq:pref (observedError h hp (x0 z) (g0 z)) t=pref (physicalCellError H P0 z) t:=
      kept_prefix_error nd h hp (originalPath z) (normalPath z) t ht
    rw [eq];exact pref_le_runAbs _ (ht.trans nd)
  · intro p hl he
    have a:=price p hl he
    have cp:0≤slabC p:=by dsimp only [slabC];positivity [slabB_nonneg p]
    have L:(fullLength j:ℝ)≤2*(n:ℝ):=by exact_mod_cast size
    apply And.intro a.1
    exact a.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) L (by norm_num)) p) cp)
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
  let j:=windowLevel n
  have P:=padded_shape hn
  exact padded_sampler_at n j (P.1.trans_eq (true_dyadic_shapes j).1.symm) P.2 h hp cap

#print axioms local_padded_sampler
end KiwiLean.R007.BlockApprox
