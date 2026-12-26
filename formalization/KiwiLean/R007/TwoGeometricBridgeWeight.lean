import KiwiLean.R007.TwoSizeFiberLikelihood
import KiwiLean.R007.TerminalBridgeWeight

/-! Independent consecutive macroscopic geometric reserves for two
distinct shapes. Their weighted lattice charges are normalized by
their actual standard deviations. Joint recorded paths and moving
target charges may be arbitrarily dependent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology

structure ReserveSequence where
  N : ℕ→ℕ
  b : ℕ→ℕ
  target : ℕ→ℕ
  p : ∀j,Fin (2*N j)→unitInterval
  hN : ∀j,1≤N j
  hdiv : Tendsto N atTop atTop
  δ : ℝ
  ρ : ℝ
  a : ℝ
  B : ℝ
  hδ : 0<δ
  hρ : 0<ρ
  ha : 0<a
  hB : 0<B
  hp : ∀j i,δ≤(p j i:ℝ)
  hr : ∀j i,ρ≤1-(p j i:ℝ)
  hw : ∀j i,a≤scaleWeights (N j) (b j) i
  hW : ∀j i,scaleWeights (N j) (b j) i≤B

namespace ReserveSequence

def law (s:ReserveSequence)(j:ℕ):Measure ℕ := chargeLaw (s.b j) (s.p j)
instance (s:ReserveSequence)(j:ℕ):IsProbabilityMeasure (s.law j):=by
  unfold law;infer_instance
def sd (s:ReserveSequence)(j:ℕ):ℝ := terminalSd (s.N j) (s.b j) (s.p j)
def cap (s:ReserveSequence):ℝ := densityCap s.δ s.ρ s.B

theorem residual_cap (s:ReserveSequence)(j r:ℕ):
    ‖s.sd j*residualMass (s.law j) (s.target j) r‖≤s.cap := by
  unfold residualMass
  have nonneg : 0≤s.sd j := by unfold sd terminalSd;positivity
  by_cases H:r≤s.target j
  · rw [ite_eq_left H,Real.norm_of_nonneg (mul_nonneg nonneg measureReal_nonneg)]
    exact sd_atom_cap (s.N j) (s.b j) (s.p j) (s.hN j) s.hδ s.hρ s.hB.le
      (s.hp j) (s.hr j) (s.hW j) _
  · rw [ite_eq_right H,mul_zero,norm_zero]
    unfold cap densityCap;positivity

theorem residual_limit (s:ReserveSequence)(r:ℕ→ℕ)(ξ:ℝ)
    (hf:∀ᶠ j in atTop,r j≤s.target j)
    (hoff:Tendsto (fun j=>(chargeMean (s.b j) (s.p j)-((s.target j-r j:ℕ):ℝ))/s.sd j)
       atTop (𝓝 ξ)) :
    Tendsto (fun j=>s.sd j*residualMass (s.law j) (s.target j) (r j))
      atTop (𝓝 (normalDensity ξ)) := by
  have H := terminal_local_limit s.N s.b (fun j=>s.target j-r j) s.p s.hN s.hdiv
    s.hδ s.hρ s.ha s.hB s.hp s.hr s.hw s.hW hoff
  refine H.congr' ?_
  filter_upwards [hf] with j hj
  simp [law,sd,residualMass,hj]

end ReserveSequence

theorem two_geometric_bridge_weight {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsFiniteMeasure μ] (a b:ReserveSequence) (T U:ℕ→Ω→ℕ)
    (hT:∀j,Measurable (T j)) (hU:∀j,Measurable (U j))
    (ξ ζ:Ω→ℝ) (A:Set Ω) (hA:MeasurableSet A)
    (hft:∀ᵐx ∂μ,∀ᶠj in atTop,T j x≤a.target j)
    (hfu:∀ᵐx ∂μ,∀ᶠj in atTop,U j x≤b.target j)
    (ht:∀ᵐx ∂μ,Tendsto
      (fun j=>(chargeMean (a.b j) (a.p j)-((a.target j-T j x:ℕ):ℝ))/a.sd j)
      atTop (𝓝 (ξ x)))
    (hu:∀ᵐx ∂μ,Tendsto
      (fun j=>(chargeMean (b.b j) (b.p j)-((b.target j-U j x:ℕ):ℝ))/b.sd j)
      atTop (𝓝 (ζ x))) :
    Tendsto (fun j=>a.sd j*b.sd j*(μ.prod ((a.law j).prod (b.law j))).real
      {z:Ω×(ℕ×ℕ) | z.1∈A ∧ T j z.1+z.2.1=a.target j ∧ U j z.1+z.2.2=b.target j}) atTop
      (𝓝 (∫ x in A,normalDensity (ξ x)*normalDensity (ζ x) ∂μ)) := by
  apply two_size_fiber_convergence μ a.law b.law T U hT hU a.target b.target
    a.sd b.sd (fun x=>normalDensity (ξ x)) (fun x=>normalDensity (ζ x)) a.cap b.cap A hA
  · intro j x;exact a.residual_cap j (T j x)
  · intro j x;exact b.residual_cap j (U j x)
  · filter_upwards [hft,ht] with x hx hξ
    exact a.residual_limit (fun j=>T j x) _ hx hξ
  · filter_upwards [hfu,hu] with x hx hζ
    exact b.residual_limit (fun j=>U j x) _ hx hζ

#print axioms two_geometric_bridge_weight
end KiwiLean.R007.BlockFourier
