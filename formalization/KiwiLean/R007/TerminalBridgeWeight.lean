import KiwiLean.R007.TerminalLocalLimit
import KiwiLean.R007.FiberLikelihood
/-! Genuine endpoint-deletion/bridge reweighting on a common outside
coupling: simultaneous data in the prefix may be dependent. The
conclusion identifies the weak likelihood for every fixed measurable
outside test after exact integer conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

def normalDensity (x:ℝ) : ℝ := Real.sqrt (2*Real.pi)*Real.exp (-x^2/2)/(2*Real.pi)
def densityCap (δ ρ B:ℝ) : ℝ := Real.sqrt (2*(B^2*(1/δ^2)))*
  (Real.sqrt (128*Real.pi/ρ)+(2*Real.pi)*(1/(ρ/64)^2))/(2*Real.pi)

theorem sd_atom_cap (N b:ℕ) (p:Fin (2*N)→unitInterval) (hN:1≤N)
    {δ ρ B:ℝ} (hd:0<δ) (hr:0<ρ) (hB:0≤B)
    (hp:∀i,δ≤(p i:ℝ)) (hf:∀i,ρ≤1-(p i:ℝ)) (hW:∀i,scaleWeights N b i≤B) (n:ℕ) :
    terminalSd N b p*(chargeLaw b p).real {n} ≤ densityCap δ ρ B := by
  let V:=rowVariance p (scaleWeights N b)
  let A:=2*(B^2*(1/δ^2))
  have A0:0≤A:=by dsimp [A];positivity
  have K : 0≤(N:ℝ) := Nat.cast_nonneg _
  have P i : 0≤scaleWeights N b i := by dsimp [scaleWeights]; positivity
  have H := rowVariance_upper p (scaleWeights N b) hd hp hB P hW
  have H' : V ≤ A*(N:ℝ) := by
    simpa only [V,A,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_left_comm,mul_comm] using H
  have vr : Real.sqrt V≤Real.sqrt A * Real.sqrt N := by
    rw [←Real.sqrt_mul A0];exact Real.sqrt_le_sqrt H'
  have hsc : terminalSd N b p ≤ Real.sqrt A*((N:ℝ)*Real.sqrt N) := by
    change (N:ℝ)*Real.sqrt V≤_
    linarith only [mul_le_mul_of_nonneg_left vr K]
  have hn i : p i≠0 := by intro H;have q:=hp i;rw [H] at q; exact not_lt_of_ge q hd
  have cap := block_scaled_probability N b hN p hn ρ hr hf n
  let mass := (chargeLaw b p).real {n}
  have mass0 : 0≤mass:=measureReal_nonneg
  apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).mpr
  change terminalSd N b p*mass*(2*Real.pi)≤ _
  calc
    _ ≤ (Real.sqrt A*((N:ℝ)*Real.sqrt N))*mass*(2*Real.pi) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc mass0) (by positivity)
    _ = Real.sqrt A*(((N:ℝ)*Real.sqrt N)*((2*Real.pi)*mass)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cap (Real.sqrt_nonneg _)

/-- Conditioning a genuine geometric reserve reweights an arbitrary
outside test by the standard normal density of its limiting residual.
Nothing is assumed about the rest of the probability space except the
stated convergence of its scalar residual and eventual feasibility. -/
theorem geometric_bridge_weight {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (N b n:ℕ→ℕ) (p:∀k,Fin (2*N k)→unitInterval) (T:ℕ→Ω→ℕ) (hT:∀j,Measurable (T j))
    (hN:∀j,1≤N j) (hdiv:Tendsto N atTop atTop)
    {δ ρ a B:ℝ} (hδ:0<δ) (hρ:0<ρ) (ha:0<a) (hB:0<B)
    (hp:∀j i,δ≤(p j i:ℝ)) (hr:∀j i,ρ≤1-(p j i:ℝ))
    (hw:∀j i,a≤scaleWeights (N j) (b j) i) (hW:∀j i,scaleWeights (N j) (b j) i≤B)
    (ξ:Ω→ℝ) (A:Set Ω) (hA:MeasurableSet A)
    (hf:∀ᵐx ∂μ,∀ᶠj in atTop,T j x≤n j)
    (hoff:∀ᵐx ∂μ,Tendsto (fun j=>(chargeMean (b j) (p j)-((n j-T j x:ℕ):ℝ))/terminalSd (N j) (b j) (p j)) atTop (𝓝 (ξ x))) :
    Tendsto (fun j=>terminalSd (N j) (b j) (p j)*
      (μ.prod (chargeLaw (b j) (p j))).real {z:Ω×ℕ | z.1∈A ∧ T j z.1+z.2=n j}) atTop
      (𝓝 (∫ x in A,normalDensity (ξ x) ∂μ)) := by
  apply size_fiber_convergence μ (fun j=>chargeLaw (b j) (p j)) T hT n _ _
    (densityCap δ ρ B) A hA
  · intro j x;unfold residualMass
    have nonneg : 0≤terminalSd (N j) (b j) (p j) := by dsimp [terminalSd];positivity
    by_cases H:T j x≤n j
    · rw [ite_eq_left H,Real.norm_of_nonneg (mul_nonneg nonneg measureReal_nonneg)]
      exact sd_atom_cap (N j) (b j) (p j) (hN j) hδ hρ hB.le (hp j) (hr j) (hW j) _
    · rw [ite_eq_right H,mul_zero,norm_zero];dsimp [densityCap];positivity
  · filter_upwards [hf,hoff] with x hx hξ
    have H := terminal_local_limit N b (fun j=>n j-T j x) p hN hdiv hδ hρ ha hB hp hr hw hW hξ
    refine H.congr' ?_
    filter_upwards [hx] with j hj
    simp [residualMass,hj]

#print axioms sd_atom_cap
#print axioms geometric_bridge_weight
end KiwiLean.R007.BlockFourier
