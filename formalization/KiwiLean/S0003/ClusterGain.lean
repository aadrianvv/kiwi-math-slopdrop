import KiwiLean.S0003.ClusterCapacity
import KiwiLean.S0003.AngularGain

/-! Uniform capacity increment for overlapping equal balls.
The separation is in units of their common radius. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Polar
open Arrangement

variable {d : ℕ}

lemma normalize_displacement [NeZero d] (z : Space d) :
    ∃ v : Direction d, z = ‖z‖ • v.val := by
  by_cases e : z = 0
  · exact ⟨Classical.arbitrary (Direction d),by simp [e]⟩
  have K : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr e
  have H : ‖z‖⁻¹ • z ∈ Direction d := by simp [norm_smul,K]
  exact ⟨⟨_,H⟩,(smul_inv_smul₀ K z).symm⟩

variable (A : Chart d) (Y : Finset (Coord d))
    (b : ∀ x ∈ cluster Y, ‖embed (A x)‖ ≤ 1)

include b

lemma rise_increment {x : Coord d} (hx : x ∈ cluster Y)
    {v : Direction d} (e : embed (A x) = ‖embed (A x)‖ • v.val) (θ : Direction d) :
    ‖embed (A x)‖ * gain v θ ≤ riseMax A Y 1 θ := by
  have G : ⟪θ.val,v.val⟫ ≤ 1 := by
    simpa using real_inner_le_norm θ.val v.val
  have H := rise_gain (norm_nonneg _) (b x hx) G
  have M : normal θ (A x) = ‖embed (A x)‖ * ⟪θ.val,v.val⟫ := by
    rw [dot_projection]
    exact (congrArg (fun z => ⟪θ.val,z⟫) e).trans (real_inner_smul_right _ _ _)
  rw [←M] at H
  exact H.trans (max_le (riseMax_bounds A Y b le_rfl one_pos θ).1
    (Finset.le_sup' (fun y => offsetRise 1 (A y) θ) hx))

lemma ball_cost_lower (hd : 3 ≤ d) :
    (∫ θ, 1 + riseMax A Y 1 θ ∂uniform d) ≤ clusterCapacity A Y 1 0 := by
  let inst : NeZero d := ⟨by omega⟩
  let R (θ : Direction d) := 1 + riseMax A Y 1 θ
  let J := fun θ => R θ ^ (d-2)
  have H (θ : Direction d) : 1 ≤ R θ ∧ |R θ| ≤ 2 := by
    obtain ⟨l,r,_⟩ := riseMax_bounds A Y b le_rfl one_pos θ
    unfold R
    rw [abs_le]
    constructor
    · linarith
    constructor <;> linarith
  have V (θ : Direction d) : R θ ≤ J θ :=
    le_self_pow₀ (H θ).1 (show d-2 ≠ 0 by omega)
  have C : Continuous R := continuous_const.add (riseMax_cont _ _ _)
  have D : Continuous J := C.pow _
  have K : Integrable R (uniform d) :=
    integrableOn_univ.mp (C.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have I : Integrable J (uniform d) :=
    integrableOn_univ.mp (D.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have W (θ φ : Direction d) : |J θ-J φ| ≤ 3^(d-2)*2 * dist θ φ := by
    apply (power_diff (d-2) (H θ).2 (H φ).2).trans
    unfold R
    rw [add_sub_add_left_eq_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using riseMax_lip A Y b le_rfl θ φ) (by positivity)
  have L := capacity_bounds (show (0:ℝ) < ((d-2:ℕ):ℝ) by exact_mod_cast show 0 < d-2 by omega)
    one_pos (by positivity : 0 ≤ (3:ℝ)^(d-2)*2) (fun θ => (H θ).1.trans (V θ)) D I W
  have E : perturb (d-2) (1:ℝ)⁻¹ (clusterChange A Y 1 0) = J := by
    ext θ
    simp [J,R,perturb,clusterChange]
  rw [clusterCapacity,E]
  exact (integral_mono K I V).trans L.1

omit b in
theorem cluster_gain (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Chart d) (Y : Finset (Coord d)),
      (∀ x ∈ cluster Y, ‖embed (A x)‖ ≤ 1) → ∀ x ∈ cluster Y,
        1 + c * ‖embed (A x)‖ ≤ clusterCapacity A Y 1 0 := by
  let inst : NeZero d := ⟨by omega⟩
  obtain ⟨c,p,g⟩ := gain_uniform d
  refine ⟨c,p,fun A Y b x hx => ?_⟩
  obtain ⟨v,e⟩ := normalize_displacement (embed (A x))
  have V : Continuous (gain v) := gain_cont.comp (continuous_const.prodMk continuous_id)
  have K : Integrable (gain v) (uniform d) :=
    integrableOn_univ.mp (V.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have I : Integrable (riseMax A Y 1) (uniform d) := integrableOn_univ.mp
    ((riseMax_cont A Y 1).continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have R := integral_mono (K.const_mul ‖embed (A x)‖) I (rise_increment A Y b hx e)
  rw [integral_const_mul] at R
  apply le_trans _ (ball_cost_lower A Y b hd)
  rw [integral_add (integrable_const _) I,integral_const,probReal_univ,one_smul,mul_comm c]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (g v) (norm_nonneg _)).trans R)

end Polar
end KiwiLean.S0003
