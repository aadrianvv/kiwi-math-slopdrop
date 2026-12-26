import KiwiLean.R033.ReverseCutModulus
import Mathlib.Topology.UniformSpace.Ascoli

/-! Compact sets in the topology of local uniform convergence for the
shifted low-frequency paths. The same modulus works for arbitrarily
large physical windows and all cut locations. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

def reverseModulusSet (s D : ℝ) : Set (ℝ → ℝ) :=
  {f | |f s| ≤ D ∧ ∀ l x t, l ≤ x → l ≤ t →
    |f x - f t| ≤ D * reverseMod s l * |x-t|}

def reversePathCompact (s D : ℝ) : Set C(ℝ,ℝ) :=
  {f | f.toFun ∈ reverseModulusSet s D}

theorem reverse_modulus_closed (s D : ℝ) : IsClosed (reverseModulusSet s D) := by
  unfold reverseModulusSet
  apply IsClosed.inter
  · exact isClosed_le (continuous_apply s).abs continuous_const
  change IsClosed {f : ℝ → ℝ | ∀ l x t, l ≤ x → l ≤ t →
    |f x - f t| ≤ D * reverseMod s l * |x-t|}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_iInter fun t =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply x).sub (continuous_apply t)).abs continuous_const

theorem reverse_modulus_bounded {s D : ℝ} {f : ℝ → ℝ} (h : f ∈ reverseModulusSet s D) (x : ℝ) :
    dist (f x) 0 ≤ D * reverseMod s (min x s) * |x-s| + D := by
  apply (dist_triangle _ (f s) _).trans
  rw [Real.dist_eq,Real.dist_eq,sub_zero]
  exact add_le_add (h.2 _ _ _ (min_le_left _ _) (min_le_right _ _)) h.1

theorem reverse_modulus_delta (s : ℝ) {D : ℝ} (dp : 0 < D) (t : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, dist x t < δ →
      ∀ f ∈ reverseModulusSet s D, dist (f x) (f t) < ε := by
  have pos := mul_pos dp (reverseMod_pos s (t-1))
  refine ⟨min 1 (ε/(D * reverseMod s (t-1))),lt_min zero_lt_one (div_pos ep pos),?_⟩
  intro x hx f hf
  rw [Real.dist_eq,lt_min_iff] at hx
  have lt : t-1 ≤ x := by linarith only [(abs_lt.mp hx.1).1]
  rw [Real.dist_eq]
  exact (hf.2 (t-1) x t lt (sub_le_self _ zero_le_one)).trans_lt
    ((mul_comm ..).trans_lt ((lt_div_iff₀ pos).mp hx.2))

theorem reverse_path_compact (s : ℝ) {D : ℝ} (dp : 0 < D) :
    IsCompact (reversePathCompact s D) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have eq : ContinuousMap.toFun '' reversePathCompact s D = reverseModulusSet s D := by
      ext f
      constructor
      · exact fun ⟨_,hf,he⟩ => he ▸ hf
      intro hf
      have cont : Continuous f := by
        apply Metric.continuous_iff.mpr
        intro t ε ep
        obtain ⟨δ,p,h⟩ := reverse_modulus_delta s dp t ep
        exact ⟨δ,p,fun x hx => h x hx f hf⟩
      exact ⟨⟨f,cont⟩,hf,rfl⟩
    rw [eq]
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (s := fun x : ℝ =>
        Metric.closedBall (0 : ℝ) (D * reverseMod s (min x s) * |x-s| + D))
          (fun _ => isCompact_closedBall _ _)) (reverse_modulus_closed s D) ?_
    exact fun _ hf x _ => Metric.mem_closedBall.mpr (reverse_modulus_bounded hf x)
  intro t
  apply Metric.equicontinuousAt_iff.mpr
  intro ε ep
  obtain ⟨δ,p,h⟩ := reverse_modulus_delta s dp t ep
  refine ⟨δ,p,fun x hx f => ?_⟩
  exact (dist_comm _ _).trans_lt (h x hx f.val.toFun f.property)

#print axioms reverse_path_compact
end KiwiLean.R033
