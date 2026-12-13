import KiwiLean.P4a.WindowFlow
import KiwiLean.P4a.L2Kernel
import KiwiLean.P4a.PositiveLimit
import KiwiLean.P4a.PerronHyp

/-! A density supplied separately for each duration suffices.
Joint measurability in duration, or any choice of versions satisfying
pointwise Chapman–Kolmogorov, is not required. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {S : Type} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
    {k : S × S → ℝ}

theorem kernel_action (hm : Measurable k) (hk : MemLp k 2 (ν.prod ν))
    (hp : ∀ᵐ z ∂ν.prod ν, 0 < k z) : KernelAction ν k (kernelOp ν k) := by
  refine ⟨hm,hp.mono (fun _ hz ↦ hz.le),?_⟩
  intro f
  exact (kernelOp_integrable hk f).and (kernelOp_apply hk f)

theorem kernel_improving (hk : MemLp k 2 (ν.prod ν)) (hp : ∀ᵐ z ∂ν.prod ν, 0 < k z) :
    Perron.Improving (kernelOp ν k) :=
  fun f hf hn ↦ kernelOp_positive hk hp f ((Lp.coeFn_nonneg f).mpr hf) hn

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure S} {D : Set S} {Z : ℝ → Ω → S} {g : S → ℝ}

def Endpoints (Z : ℝ → Ω → S) (g : S → ℝ) (P : Measure Ω) (t : ℝ) :=
  (P.restrict (window Z g (grid t) 0)).map (fun ω ↦ (Z 0 ω,Z t ω))

structure KilledKernel (Z : ℝ → Ω → S) (g : S → ℝ) (P : Measure Ω)
    (ν : Measure S) (K : ℝ → S × S → ℝ) : Prop where
  meas : ∀ t > 0, Measurable (K t)
  mem : ∀ t > 0, MemLp (K t) 2 (ν.prod ν)
  pos : ∀ t > 0, ∀ᵐ z ∂ν.prod ν, 0 < K t z
  law : ∀ t > 0, Endpoints Z g P t =
    (ν.prod ν).withDensity (fun p ↦ ENNReal.ofReal (K t p))

omit [IsFiniteMeasure ν] in
theorem killed_kernel_of_density
    (hd : ∀ t > 0, EquivalentL2 (ν.prod ν) (Endpoints Z g P t)) :
    ∃ K : ℝ → S × S → ℝ, KilledKernel Z g P ν K := by
  unfold EquivalentL2 at hd
  choose! K hm hk hp he using hd
  exact ⟨K,hm,hk,hp,he⟩

theorem KilledKernel.action {K : ℝ → S × S → ℝ} (h : KilledKernel Z g P ν K)
    (t : ℝ) (ht : 0 < t) : KernelAction ν (K t) (kernelOp ν (K t)) :=
  kernel_action (h.meas _ ht) (h.mem _ ht) (h.pos _ ht)

#print axioms kernel_improving
#print axioms killed_kernel_of_density
#print axioms KilledKernel.action
end
end KiwiLean.P4a
