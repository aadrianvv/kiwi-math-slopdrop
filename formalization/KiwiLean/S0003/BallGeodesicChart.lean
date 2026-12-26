import KiwiLean.S0003.BallArbitraryCenters
import KiwiLean.S0003.GeodesicCollarGeometry
import KiwiLean.S0003.BallPhysicalChartInputs
/-! Genuine finite-chart lower bound for disjoint groups of geodesic
targets. Chart values and their true Jacobian densities are read on the
given regions. Outer collars may overlap; disjoint inner images follow
from the actual distances between physical marked centers. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]
variable {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem actual_geodesic_target_energy (ξ:Measure X) (I:Finset ι) (μ:Measure H) [μ.IsAddHaarMeasure]
    (β:ℕ) (bp:0<β) (dim:Module.finrank ℝ H=β+2) (f g:X→ℝ) (g0:∀p,0≤g p)
    (gi:Integrable g ξ) (fi:Integrable (fun p=>(f p)^2) ξ) (a b:ι→H) (φ:ι→H→X)
    (φm:∀i∈I,Measurable (φ i)) (F:ι→H→ℝ) (sm:∀i∈I,ContDiff ℝ 1 (F i))
    (J:ι→H→ℝ≥0∞) (j:ℝ≥0) (jp:0<j)
    {r K L R ε Q P:ℝ} (rp:0<r) (kp:0<K) (l50:50≤L) (ep:0<ε) (e1:ε≤1)
    (outer:2*((r/K)*L)≤R) (q0:0≤Q)
    (poin:(∫p,(f p)^2 ∂ξ)≤P*(∫p,g p ∂ξ))
    (sep:∀i∈I,∀l∈I,l≠i→∀p∈({φ i (a i),φ i (b i)}:Set X),∀q∈({φ l (a l),φ l (b l)}:Set X),
      2*(K*(2*((r/K)*L)))<dist p q)
    (dom:∀i∈I,∀p∈twinCollar (φ i (a i)) (φ i (b i)) r,1≤f p)
    (lip:∀i∈I,∀x∈twoChart (a i) (b i) (2*R),∀y∈twoChart (a i) (b i) (2*R),dist (φ i x) (φ i y)≤K*dist x y)
    (chg:∀i∈I,((μ.restrict (twoChart (a i) (b i) (2*R))).withDensity (J i)).map (φ i)≤ξ)
    (low:∀i∈I,∀x∈twoChart (a i) (b i) (2*R),(j:ℝ≥0∞)≤J i x)
    (val:∀i∈I,∀x∈twoChart (a i) (b i) (2*R),F i x=f (φ i x))
    (der:∀i∈I,∀x∈twoChart (a i) (b i) (2*R),‖fderiv ℝ (F i) x‖^2≤Q*g (φ i x)):
    ((r/K)^β*((β:ℝ)*μ.toSphere.real univ)*(1-ε))*
      (∑i∈I,(1+twoBallGain (Module.finrank ℝ H)*min (dist (φ i (a i)) (φ i (b i))/r) 1)) ≤
      (Q/(j:ℝ)+(I.card:ℝ)*((16*50^β/(ε*L^β))*(Q/(j:ℝ))+
        ((4*2^(β+2)*(β:ℝ)*50^β*(r/K)^β)/(ε*R^(β+2)))*(P/(j:ℝ))))*(∫p,g p ∂ξ) :=by
  classical
  let ρ:=r/K
  let h:=2*(ρ*L)
  let m:=fun i=>twinCollar (φ i (a i)) (φ i (b i)) (K*h)
  have ρ0:0<ρ:=div_pos rp kp
  have lp:0<L:=by linarith
  have h0:0<h:=by dsimp only [h];positivity
  have hr:h≤R:=outer
  have rR:h≤2*R:=by linarith
  have rsmall:ρ≤h:=by
    dsimp only [h]
    nlinarith only [mul_nonneg ρ0.le (show 0≤2*L-1 by linarith)]
  have tR:ρ≤2*R:=rsmall.trans rR
  have smm (i:ι):MeasurableSet (m i):=measurableSet_closedBall.union measurableSet_closedBall
  have dis:Set.Pairwise (↑I) (fun i l=>Disjoint (m i) (m l)):=by
    intro i hi l hl neq
    exact true_geodesic_collar_disjoint _ _ _ _ (sep i hi l hl (Ne.symm neq))
  have smallGeo (i:ι) (hi:i∈I):MapsTo (φ i) (twoChart (a i) (b i) h) (m i):=
    twinCollar_mapsTo (φ i) (a i) (b i) h0.le rR kp.le (lip i hi)
  let target (i:ι) (hi:i∈I):=
    physical_targets_and_separation (φ i) (a i) (b i) (twoChart (a i) (b i) (2*R))
      rp kp (twinCollar_mono _ _ tR) (lip i hi)
  let reads (i:ι) (hi:i∈I):=
    physical_chart_reads μ ξ (φ i) (φm i hi) (J i) j jp
      (U:=twoChart (a i) (b i) h) (V:=twoChart (a i) (b i) (2*R)) (m:=m i)
      (measurableSet_closedBall.union measurableSet_closedBall) (measurableSet_closedBall.union measurableSet_closedBall)
      (smm i) (twinCollar_mono _ _ rR) (smallGeo i hi) (low i hi) (chg i hi)
      (fun x=>‖fderiv ℝ (F i) x‖^2) (fun x=>(F i x)^2) g f
      ((((sm i hi).continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
        ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)))
      (((sm i hi).continuous.pow 2).continuousOn.integrableOn_compact
        ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)))
      gi g0 fi q0 (der i hi) (fun x hx=>congrArg (fun z:ℝ=>z^2) (val i hi x hx)) poin
  have chartFloor:=actual_center_chart_floor ξ I m (fun i _=>smm i) dis g gi g0 μ β bp dim F sm a b ρ0
    l50 ep e1 outer (div_nonneg q0 (show 0≤(j:ℝ) by positivity))
    (fun i hi x hx=>by rw [val i hi x (twinCollar_mono _ _ tR hx)];exact dom i hi _ ((target i hi).1 hx))
    (fun i hi=>(reads i hi).1) (fun i hi=>(reads i hi).2.1) (fun i hi=>(reads i hi).2.2)
  have G:0≤twoBallGain (Module.finrank ℝ H):=(twoBallGain_pos Module.finrank_pos).le
  have gain:=Finset.sum_le_sum (s:=I) (fun i hi=>add_le_add (show (1:ℝ)≤1 from le_rfl)
    (mul_le_mul_of_nonneg_left (target i hi).2 G))
  exact (mul_le_mul_of_nonneg_left gain
    (mul_nonneg (mul_nonneg (pow_nonneg ρ0.le _) (mul_nonneg (Nat.cast_nonneg β) measureReal_nonneg)) (sub_nonneg.mpr e1))).trans chartFloor

#print axioms actual_geodesic_target_energy
end KiwiLean.S0003
