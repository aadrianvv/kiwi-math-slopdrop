import KiwiLean.R033.ObservablePrice
/-! Honest two-channel conditioning for arbitrary jointly marked
coefficient blocks. The two Brownian observations have an independent
joint marginal, although both may be coupled to the same coefficient
data. Fresh outside noises are independent with a specified product law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory
def doubleSection {Y X V W H:Type}(U:Y→X×V)(A:Set (X×W))(B:Set (V×H)):Set (Y×(W×H)):=
  {z|((U z.1).1,z.2.1)∈A ∧ ((U z.1).2,z.2.2)∈B}

theorem doubleSection_meas {Y X V W H:Type}[MeasurableSpace Y][MeasurableSpace X][MeasurableSpace V]
    [MeasurableSpace W][MeasurableSpace H] {U:Y→X×V}(u:Measurable U)
    {A:Set (X×W)}(ma:MeasurableSet A){B:Set (V×H)}(mb:MeasurableSet B):
    MeasurableSet (doubleSection U A B):=
  ((u.fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd) ma).inter
    ((u.snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd) mb)

theorem doubleSection_mass {Y X V W H:Type}[MeasurableSpace Y][MeasurableSpace X][MeasurableSpace V]
    [MeasurableSpace W][MeasurableSpace H] {ν:Measure Y}{α:Measure X}{β:Measure V}(μ:Measure W)(ρ:Measure H)
    [IsProbabilityMeasure ν][IsProbabilityMeasure α][IsProbabilityMeasure β][IsProbabilityMeasure μ][IsProbabilityMeasure ρ]
    {U:Y→X×V}(u:MeasurePreserving U ν (α.prod β)){A:Set (X×W)}(ma:MeasurableSet A){B:Set (V×H)}(mb:MeasurableSet B):
    (ν.prod (μ.prod ρ)).real (doubleSection U A B)=(α.prod μ).real A*(β.prod ρ).real B:=by
  let d:=fun x:X=>μ.real (Prod.mk x ⁻¹' A)
  let e:=fun x:V=>ρ.real (Prod.mk x ⁻¹' B)
  have D:Measurable d:=(measurable_measure_prodMk_left ma).ennreal_toReal
  have E:Measurable e:=(measurable_measure_prodMk_left mb).ennreal_toReal
  have norm {T S:Type}[MeasurableSpace T][MeasurableSpace S](v:Measure T)(z:Measure S)
      [IsProbabilityMeasure v][IsProbabilityMeasure z](C:Set (T×S))(mc:MeasurableSet C):
      (v.prod z).real C=∫t,z.real (Prod.mk t ⁻¹' C) ∂v:=by
    simpa only [inter_univ,Set.preimage_univ,Measure.restrict_univ] using
      (prefix_section_fubini v z mc (E:=univ) MeasurableSet.univ)
  have fact(y:Y):(μ.prod ρ).real (Prod.mk y ⁻¹' doubleSection U A B)=d (U y).1*e (U y).2:=
    measureReal_prod_prod (Prod.mk (U y).1 ⁻¹' A) (Prod.mk (U y).2 ⁻¹' B)
  rw [norm ν _ _ (doubleSection_meas u.measurable ma mb)]
  simp_rw [fact]
  have mf:Measurable (fun z:X×V=>d z.1*e z.2):=(D.comp measurable_fst).mul (E.comp measurable_snd)
  have K: (∫y,d (U y).1*e (U y).2 ∂ν) = ∫z,d z.1*e z.2 ∂α.prod β:=by
    rw [←u.map_eq]
    exact (integral_map u.measurable.aemeasurable mf.aestronglyMeasurable).symm
  rw [K,integral_prod_mul,norm α μ A ma,norm β ρ B mb]

theorem two_channel_marked_price {Y X V W H:Type}[MeasurableSpace Y][MeasurableSpace X][MeasurableSpace V]
    [MeasurableSpace W][MeasurableSpace H] {ν:Measure Y}{α:Measure X}{β:Measure V}(μ:Measure W)(ρ:Measure H)
    [IsProbabilityMeasure ν][IsProbabilityMeasure α][IsProbabilityMeasure β][IsProbabilityMeasure μ][IsProbabilityMeasure ρ]
    {U:Y→X×V}(u:MeasurePreserving U ν (α.prod β)){A:Set (X×W)}(ma:MeasurableSet A){B:Set (V×H)}(mb:MeasurableSet B)
    (pa:0<(α.prod μ).real A)(pb:0<(β.prod ρ).real B)(f:X→ℝ)(g:V→ℝ)
    (mf:Measurable f)(mg:Measurable g)(f0:∀x,0≤f x)(f₂:MemLp f 2 α)(g₂:MemLp g 2 β)
    (da:∀x,μ.real (Prod.mk x ⁻¹' A)≤(α.prod μ).real A*f x)
    (db:∀x,ρ.real (Prod.mk x ⁻¹' B)≤(β.prod ρ).real B*g x)
    (e:Y→ℝ)(e0:∀y,0≤e y)(e₂:MemLp e 2 ν):
    let C:=doubleSection U A B
    ((∫z in C,e z.1 ∂ν.prod (μ.prod ρ))/(ν.prod (μ.prod ρ)).real C)^2
    ≤(∫y,e y^2 ∂ν)*((∫x,f x^2 ∂α)*(∫x,g x^2 ∂β)):=by
  let C:=doubleSection U A B
  let wa:=fun y=>f (U y).1*g (U y).2
  obtain ⟨W₂,Wm⟩:=product_density_moment u mf mg f₂ g₂
  have mass:=(doubleSection_mass μ ρ u ma mb)
  have pos:0<(ν.prod (μ.prod ρ)).real C:=mass.symm ▸ mul_pos pa pb
  have dom(y:Y):(μ.prod ρ).real (Prod.mk y ⁻¹' C)≤(ν.prod (μ.prod ρ)).real C*wa y:=by
    rw [mass]
    change (μ.prod ρ).real ((Prod.mk (U y).1 ⁻¹' A) ×ˢ (Prod.mk (U y).2 ⁻¹' B))≤_
    rw [measureReal_prod_prod]
    refine (mul_le_mul (da _) (db _) measureReal_nonneg (mul_nonneg pa.le (f0 _))).trans_eq ?_
    dsimp only [wa];ring
  have J:=coupled_observable_price ν (μ.prod ρ) (doubleSection_meas u.measurable ma mb) _ pos W₂ e₂ e0 dom
  rw [Wm] at J
  exact J
#print axioms doubleSection_mass
#print axioms two_channel_marked_price
end KiwiLean.R033
