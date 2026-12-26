import KiwiLean.R033.FourDiskApprox
import KiwiLean.R033.FixedTests

/-! A common subsequence along which both small polynomial tests and
all four terminal polynomial tests jointly converge for every pair
of compact cutoffs. The statement allows an atom at zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem physical_compact_cluster (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 0 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ {r K : ℝ}, 0 < r → r < 1 → 0 ≤ K → ∃ p : ℝ,
      Tendsto (fun n => (terminalConditional F W L η (d (j n))).real
        (physicalTerminalTest F (d (j n)) K ∩ physicalSmallTest F (d (j n)) r)) atTop (𝓝 p) := by
  obtain ⟨μ,Q,j,mono,_,_,cl⟩ := polynomial_endpoint_cluster F ν H W raw ind noise good
    hg bp I big even d4 lp η
  refine ⟨j,mono,?_⟩
  intro r K rp r1 kp
  let V := fun n => terminalConditional F W L η (d (j n))
  let : ∀ n, IsFiniteMeasure (V n) := fun n => terminal_finite F W L η (d (j n))
  refine limit_by_fixed_tests V (fun n => physicalTerminalTest F (d (j n)) K)
    (fun n => physicalSmallTest F (d (j n)) r) ?_
  intro ε ep
  obtain ⟨m,S,mp,ms,approx⟩ := four_disk_approx F ν H m0 m2 W raw ind noise big lp η rp r1 ep
  let X := seqPrefix m ∘ ordinaryPhysicalStream F
  let E := firstWorlds F ⁻¹' ((X ⁻¹' S) ×ˢ (X ⁻¹' S))
  exact ⟨E,_,cl m mp S S ms ms kp,mono.tendsto_atTop.eventually approx⟩

#print axioms physical_compact_cluster
end KiwiLean.R033
