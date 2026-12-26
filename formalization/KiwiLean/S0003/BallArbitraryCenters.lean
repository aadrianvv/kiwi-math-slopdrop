import KiwiLean.S0003.BallChartedFloor
import Mathlib.Analysis.Normed.Module.RCLike.Real
/-! Remove the polar parametrization of the marked second center. The
zero-offset case is included; it does not impose a fictitious direction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped BigOperators
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H]

theorem center_as_ray (a b:H):∃e:sphere (0:H) 1,b=a+dist a b • (e:H):=by
  by_cases h:a=b
  · subst b
    obtain ⟨e,he⟩:=NormedSpace.sphere_nonempty (x:=(0:H)) (r:=1) |>.mpr (by norm_num)
    exact ⟨⟨e,he⟩,by simp⟩
  · have nz:(b-a)≠0:=sub_ne_zero.mpr (Ne.symm h)
    have nz':‖b-a‖≠0:=norm_ne_zero_iff.mpr nz
    let e:H:=‖b-a‖⁻¹ • (b-a)
    have he:e∈sphere (0:H) 1:=by
      rw [mem_sphere_zero_iff_norm]
      dsimp only [e]
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ nz']
    refine ⟨⟨e,he⟩,?_⟩
    rw [dist_comm a b,dist_eq_norm]
    change b=a+‖b-a‖ • (‖b-a‖⁻¹ • (b-a))
    rw [smul_smul,mul_inv_cancel₀ nz',one_smul]
    abel

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem actual_center_chart_floor {X ι:Type*} [MeasurableSpace X] (ξ:Measure X)
    (I:Finset ι) (m:ι→Set X) (ms:∀i∈I,MeasurableSet (m i))
    (dis:Set.Pairwise (↑I) (fun i j=>Disjoint (m i) (m j))) (g:X→ℝ) (gi:Integrable g ξ) (g0:∀x,0≤g x)
    (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β) (dim:Module.finrank ℝ H=β+2)
    (F:ι→H→ℝ) (sm:∀i∈I,ContDiff ℝ 1 (F i)) (a b:ι→H)
    {ρ L R ε Λ P:ℝ} (rp:0<ρ) (l50:50≤L) (ep:0<ε) (e1:ε≤1) (outer:2*(ρ*L)≤R) (Λ0:0≤Λ)
    (dom:∀i∈I,∀x∈twoChart (a i) (b i) ρ,1≤F i x)
    (small:∀i∈I,(∫x in twoChart (a i) (b i) (2*(ρ*L)),‖fderiv ℝ (F i) x‖^2 ∂μ)≤Λ*(∫p in m i,g p ∂ξ))
    (large:∀i∈I,(∫x in twoChart (a i) (b i) (2*R),‖fderiv ℝ (F i) x‖^2 ∂μ)≤Λ*(∫p,g p ∂ξ))
    (poin:∀i∈I,(∫x in twoChart (a i) (b i) (2*R),(F i x)^2 ∂μ)≤P*(∫p,g p ∂ξ)):
    (ρ^β*((β:ℝ)*μ.toSphere.real univ)*(1-ε))*
      (∑i∈I,(1+twoBallGain (Module.finrank ℝ H)*min (dist (a i) (b i)/ρ) 1)) ≤
      (Λ+(I.card:ℝ)*((16*50^β/(ε*L^β))*Λ+
        ((4*2^(β+2)*(β:ℝ)*50^β*ρ^β)/(ε*R^(β+2)))*P))*(∫p,g p ∂ξ) :=by
  classical
  choose e he using fun i=>center_as_ray (a i) (b i)
  apply actual_charted_capacity_floor ξ I m ms dis g gi g0 μ β bp dim F sm a e
    (fun i=>dist (a i) (b i)) (fun _ _=>dist_nonneg) rp l50 ep e1 outer Λ0
  · intro i hi
    rw [←he i]
    exact dom i hi
  · intro i hi
    rw [←he i]
    exact small i hi
  · intro i hi
    rw [←he i]
    exact large i hi
  · intro i hi
    rw [←he i]
    exact poin i hi

#print axioms center_as_ray
#print axioms actual_center_chart_floor
end KiwiLean.S0003
