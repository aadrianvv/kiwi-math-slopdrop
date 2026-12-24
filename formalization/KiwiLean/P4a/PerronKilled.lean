import KiwiLean.P4a.PerronRateBlock
import KiwiLean.P4a.PerronWindow
import KiwiLean.P4a.BarrierStart
import KiwiLean.P4a.BarrierGrid
import KiwiLean.P4a.MarkovPair
import KiwiLean.P4a.WindowDensity

/-! The exact unit-time eigenvalue in the very same realization and
the very same versions of the density kernels as the moving blocks. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4b
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [IsProbabilityMeasure μ]
    [Add S] [MeasurableAdd₂ S] {Z : ℝ → Ω → S} {g : S → ℝ}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ}

theorem MarkovState.killed_rate (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (F : FBM H) (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (he : ∀ s, ⇑(J (lampertiLoad h₀ h₁ s)) =ᵐ[P] g ∘ Z s)
    (h : InitialMode J h₀ h₁ Z)
    {T : ℝ → Perron.Op (μ.restrict (negative g))} {K : ℝ → S × S → ℝ}
    (ht : Perron.Flow T)
    (hk : ∀ t > 0, KernelAction (μ.restrict (negative g)) (K t) (T t))
    (h₂ : ∀ t > 0, MemLp (K t) 2 ((μ.restrict (negative g)).prod (μ.restrict (negative g))))
    (hp : ∀ t > 0, (P.restrict (window Z g (grid t) 0)).map (fun ω ↦ (Z 0 ω,Z t ω)) =
      ((μ.restrict (negative g)).prod (μ.restrict (negative g))).withDensity
        (fun p ↦ ENNReal.ofReal (K t p))) :
    Perron.Priced T H := by
  have hd : MeasurableSet (negative g) := measurableSet_lt hg measurable_const
  obtain ⟨w,hw,hw₂,hw₀,hwP,hD,hp'⟩ := h.start hJ hg he pastGrid pastGrid_le pastGrid_zero
    (past_barrier_pos F hJ h₀ h₁ pastGrid pastGrid_le)
  obtain ⟨x,y,hx,hy,hx',hy',ha⟩ := hm.pairing hs hZ hl hg grid
    (fun _ ht' i ↦ (grid_mem ht'.le i).1) hd K (fun t ht' ↦ (hk t ht').meas)
    h₂ (fun t ht' ↦ (hk t ht').nonneg) hp (hw.comp (prior_meas hZ 0))
    hw₂ hw₀ hwP hD hw EventuallyEq.rfl T
    (fun t ht' f ↦ ((hk t ht').row f).mono fun _ hz ↦ hz.2)
  refine ht.priced F h₀ h₁ hx hy hx' hy' fun t ht' ↦ ?_
  rw [survival_grids F hJ h₀ h₁ ht'.le,Measure.real,hp' t ht']
  exact ha t ht'

theorem MarkovState.priced_flow (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (F : FBM H) (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (he : ∀ s, ⇑(J (lampertiLoad h₀ h₁ s)) =ᵐ[P] g ∘ Z s)
    (h : InitialMode J h₀ h₁ Z)
    (hdensity : ∀ t > 0, EquivalentL2
      ((μ.restrict (negative g)).prod (μ.restrict (negative g)))
      ((P.restrict (window Z g (grid t) 0)).map (fun ω ↦ (Z 0 ω,Z t ω)))) :
    ∃ K : ℝ → S × S → ℝ, KilledKernel Z g P (μ.restrict (negative g)) K ∧
      Perron.Flow (fun t ↦ kernelOp (μ.restrict (negative g)) (K t)) ∧
      Perron.Priced (fun t ↦ kernelOp (μ.restrict (negative g)) (K t)) H := by
  have hd : MeasurableSet (negative g) := measurableSet_lt hg measurable_const
  have hu := negative_nonzero (readout_standard hJ h₀ h₁ (hl 0) hg he)
  obtain ⟨B,_,hc,_,he'⟩ := continuous_output hJ h₀ h₁
  let Y := fun t ω ↦ exp (-(H*t)) * B (exp t) ω
  have hy (s : ℝ) : Y s =ᵐ[P] g ∘ Z s := (he' s).symm.trans (he s)
  have hc' (ω : Ω) : Continuous (fun t ↦ Y t ω) :=
    (by fun_prop : Continuous (fun t ↦ exp (-(H*t)))).mul ((hc ω).comp continuous_exp)
  obtain ⟨K,hK⟩ := killed_kernel_of_density
    (ν := μ.restrict (negative g)) (Z := Z) (g := g) (P := P) hdensity
  have hT := hK.perron hm hs hZ hl hg hy hc' hd hu
  exact ⟨K,hK,hT,hm.killed_rate hs hZ hl hg F hJ h₀ h₁ he h hT hK.action hK.mem hK.law⟩

#print axioms MarkovState.killed_rate
#print axioms MarkovState.priced_flow
end
end KiwiLean.P4a
