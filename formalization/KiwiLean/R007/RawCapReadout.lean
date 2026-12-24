import KiwiLean.R007.WhiteCutSupport
/-! Raw observations and the entire local position cap are determined by
that cap's private residual sheet and just the two boundary-state coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal RealInnerProductSpace
def fluxCoeff (u p : Driving) := ⟪u,p⟫ / ⟪p,p⟫

theorem raw_export_split (u p : Driving) : u=fluxResidual u p + fluxCoeff u p • p :=
  (sub_add_cancel _ _).symm

theorem left_cap_readout {t c : ℝ} (h : t≤c) :
    let u := localLoad (Iic c) measurableSet_Iic t
    load t = fluxResidual u (pastFlux c) + fluxCoeff u (pastFlux c) • pastFlux c + exp (-(c-t)/2) • endNoise c := by
  intro u
  rw [← raw_export_split]
  exact (full_cut_position c t).trans (congrArg (u+·) (exported_future h))

theorem right_cap_readout {t c : ℝ} (h : c≤t) :
    let v := localLoad (Ioi c) measurableSet_Ioi t
    load t = exp (-(t-c)/2) • pastFlux c + (fluxResidual v (endNoise c) + fluxCoeff v (endNoise c) • endNoise c) := by
  intro v
  rw [← raw_export_split]
  exact (full_cut_position c t).trans (congrArg (·+v) (exported_past h))

theorem raw_white_readout {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (u p : Driving) :
    ⇑(J u) =ᵐ[P] fun w => J (fluxResidual u p) w + fluxCoeff u p * J p w := by
  let c := fluxCoeff u p
  let A := J (fluxResidual u p)
  let B := J p
  have E : J u=A+c • B := by
    calc
      J u=J (fluxResidual u p+c • p) := congrArg J (raw_export_split u p)
      _= _ := by rw [map_add,map_smul]
  filter_upwards [Lp.coeFn_add A (c • B),Lp.coeFn_smul c B] with w h k
  rw [E,h]
  change A w+(c • B) w=A w+c*B w
  rw [k]
  rfl
#print axioms raw_white_readout
#print axioms left_cap_readout
#print axioms right_cap_readout
end KiwiLean.R007.Gaussian
