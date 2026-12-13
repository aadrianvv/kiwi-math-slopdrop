import KiwiLean.P5a.LatticeSlots
import KiwiLean.P5a.RecordContract
import KiwiLean.P5a.CrossingScheme
import KiwiLean.P5a.DualUniform

/-! Lattice transfer for a deterministic table of skeleton words.
Use a single event per selected crossing. In particular there is no
pair-correlation or local-limit input for the lattice branch. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open AddSubgroup MeasureTheory ProbabilityTheory Set Local Launch Replay
noncomputable section

def Purchases (π : Measure Proposal) (h R K γ : ℝ) : Prop :=
  ∀ (N k : ℕ), k < N → ∀ w : ℕ → Bool, w k = true →
    controlled R (R/5) K N k w →
      γ * (1/2:ℝ)^N ≤ (source π).real (winner R h N k w)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {π : Measure Proposal} [IsProbabilityMeasure π]
  {R h c A K γ : ℝ} {N W B : ℕ}

set_option maxHeartbeats 800000 in
theorem lattice_scheme (hx : IID X μ) (hr : 0 < R) (hp : ∀ᵐ p ∂π, live p)
    (he : singleLaw π = μ.map (X 0))
    (hh : 0 < h) (hh' : h ≤ R) (hl : ∀ᵐ x ∂μ.map (X 0), x ∈ zmultiples h)
    (hg : 0 < γ) (hw : Purchases π h R K γ)
    (ho : OrderedRows N W B R (R/5) c K)
    (ht : Integrable (fun ω ↦ (time R N ω : ℝ)) (source π))
    (ht' : (∫ ω, (time R N ω : ℝ) ∂source π) ≤ A*N) :
    Nonempty (Scheme (source π) X μ N ((W:ℝ)*B) (γ*c) 1 1 A 0) := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  have law : IdentDistrib (output R N) (sample X) (source π) μ := by
    refine ⟨(output_meas R N).aemeasurable,hx.sample_meas.aemeasurable,?_⟩
    have hh : μ.map (sample X) = Measure.infinitePi (fun i ↦ μ.map (X i)) :=
      hx.indep.map_fun_eq_infinitePi_map hx.meas
    rw [output_law hp hr,hh]
    exact congrArg Measure.infinitePi (funext fun i ↦ he.trans (hx.law 0 i).map_eq)
  have hl' : ∀ᵐ ω ∂μ, X 0 ω ∈ zmultiples h :=
    (ae_map_iff (hx.meas 0).aemeasurable (axis_meas h)).mp hl
  have axis : ∀ᵐ ω ∂source π, ∀ i, output R N ω i ∈ zmultiples h := by
    refine ae_all_iff.mpr fun i ↦ ?_
    exact (law.symm.comp (measurable_pi_apply i)).ae_mem_snd (axis_meas h)
      ((hx.law 0 i).ae_mem_snd (axis_meas h) hl')
  obtain ⟨r,_,hcount,hrow⟩ := ho
  have hs (w) : ((r w).card:ℝ) ≤ W*(B:ℝ) := by exact_mod_cast (hrow w).1
  have hedge (w) (i : ℕ) (hi : i ∈ r w) :
      i < N ∧ γ * (1/2:ℝ)^N ≤ (source π).real (winner R h N i (expand w)) := by
    obtain ⟨hn,hu,hc,_⟩ := (hrow w).2 i hi
    exact ⟨hn,hw N i hn _ hu hc⟩
  have hord : Ordered R r := by
    intro w k hk l hl hlt
    exact (((hrow w).2 k hk).2.2.2.2 l hl hlt).imp And.left id
  have hb := pool_bounds hp hr r hs hedge
  have hx' := pool_slots hp hr hh hh' axis r hs hord
  refine ⟨⟨output R N,law,N,1,by decide,(fun i _ ↦ pool R h r (N-1-i)),
    (fun _ _ _ _ ↦ pool_meas _ _ _ _),time R N,ht,ht',?_,?_,?_,?_⟩⟩
  · simp only [Finset.sum_range_one]
    refine le_trans ?_ hb.1
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hcount hg.le)
  · simp only [Finset.sum_range_one,one_mul]
    exact hb.2
  · intro _ _ _ _ hr hs
    omega
  · filter_upwards [hx'] with ω hω
    obtain ⟨S,t,hS,ht,hm⟩ := hω
    rw [one_mul]
    exact ⟨S,fun i _ ↦ t i,hS,fun i hi _ _ ↦ ht i hi,
      fun i j hij hj _ _ _ _ ↦ hm i j hij hj⟩

#print axioms lattice_scheme
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
