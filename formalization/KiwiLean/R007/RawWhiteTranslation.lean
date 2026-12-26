import KiwiLean.R007.WhiteResidualCap
import KiwiLean.R007.JointGramLaw
/-! The private cap law is independent of its absolute location. This is
translation invariance of the actual raw white coordinates, not only
stationarity of the output positions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
def whiteShift (c : ℝ) : Driving →ₗᵢ[ℝ] Driving :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => x+(-c)) (measurePreserving_add_right volume (-c))

theorem shifted_load (c t : ℝ) : whiteShift c (load t)=load (c+t) := by
  let f := fun x : ℝ => x+(-c)
  have pres : MeasurePreserving f volume volume := measurePreserving_add_right volume (-c)
  have E : ⇑(whiteShift c (load t))=ᵐ[volume] (fun x => cusp (x-t)) ∘ f :=
    (Lp.coeFn_compMeasurePreserving _ pres).trans (pres.quasiMeasurePreserving.ae_eq_comp (load_ae _))
  apply Lp.ext
  filter_upwards [E,load_ae (c+t)] with x a b
  rw [a,b]
  change cusp ((x+(-c))-t)=cusp (x-(c+t))
  congr 1;ring

theorem shifted_past_flux (c : ℝ) : whiteShift c (pastFlux 0)=pastFlux c := by
  let f := fun x : ℝ => x+(-c)
  have pres : MeasurePreserving f volume volume := measurePreserving_add_right volume (-c)
  have E : ⇑(whiteShift c (pastFlux 0))=ᵐ[volume] (Iic (0:ℝ)).indicator (fun z => cusp (z-0)) ∘ f :=
    (Lp.coeFn_compMeasurePreserving _ pres).trans
      (pres.quasiMeasurePreserving.ae_eq_comp (localLoad_ae _ measurableSet_Iic 0))
  apply Lp.ext
  filter_upwards [E,localLoad_ae (Iic c) measurableSet_Iic c] with x a b
  change pastFlux c x=(Iic c).indicator (fun z=>cusp (z-c)) x at b
  rw [a,b];change (Iic (0:ℝ)).indicator _ (x+(-c))=(Iic c).indicator _ x
  by_cases h : x≤c
  · rw [indicator_of_mem (show x+(-c)∈Iic (0:ℝ) from by change x+(-c)≤0;linarith),
      indicator_of_mem (show x∈Iic c from h)]
    simp [sub_eq_add_neg]
  · simp [indicator_of_notMem (show x+(-c)∉Iic (0:ℝ) from by change ¬x+(-c)≤0;linarith),
      indicator_of_notMem (show x∉Iic c from h)]

theorem shifted_future_flux (c : ℝ) : whiteShift c (endNoise 0)=endNoise c := by
  let f := fun x : ℝ => x+(-c)
  have pres : MeasurePreserving f volume volume := measurePreserving_add_right volume (-c)
  have E : ⇑(whiteShift c (endNoise 0))=ᵐ[volume] (Ioi (0:ℝ)).indicator (fun z => cusp (z-0)) ∘ f :=
    (Lp.coeFn_compMeasurePreserving _ pres).trans
      (pres.quasiMeasurePreserving.ae_eq_comp (localLoad_ae _ measurableSet_Ioi 0))
  apply Lp.ext
  filter_upwards [E,localLoad_ae (Ioi c) measurableSet_Ioi c] with x a b
  change endNoise c x=(Ioi c).indicator (fun z=>cusp (z-c)) x at b
  rw [a,b];change (Ioi (0:ℝ)).indicator _ (x+(-c))=(Ioi c).indicator _ x
  by_cases h : c<x
  · rw [indicator_of_mem (show x+(-c)∈Ioi (0:ℝ) from by change 0<x+(-c);linarith),
      indicator_of_mem (show x∈Ioi c from h)]
    simp [sub_eq_add_neg]
  · simp [indicator_of_notMem (show x+(-c)∉Ioi (0:ℝ) from by change ¬0<x+(-c);linarith),
      indicator_of_notMem (show x∉Ioi c from h)]

theorem shifted_residual (u p : Driving) (c : ℝ) :
    whiteShift c (fluxResidual u p)=fluxResidual (whiteShift c u) (whiteShift c p) := by
  simp only [fluxResidual,map_sub,map_smul,LinearIsometry.inner_map_map]

theorem translated_raw_law {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (u : ι → Driving) (c : ℝ) :
    IdentDistrib (fun w i => J (whiteShift c (u i)) w) (fun w i => J (u i) w) P P :=
  joint_gram_law law law _ _ (fun i j => (whiteShift c).inner_map_map (u i) (u j))
#print axioms shifted_past_flux
#print axioms shifted_future_flux
#print axioms shifted_residual
#print axioms translated_raw_law
end KiwiLean.R007.Gaussian
