import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Compactness and separation furnish a coercive linear coordinate
on every closed convex pointed cone in finite dimension. -/
namespace KiwiLean.P5e.Squash
open Metric Set Finset
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Pointed (K : Set E) : Prop where
  closed : IsClosed K
  convex : Convex ℝ K
  zero : (0:E) ∈ K
  smul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K
  pointed : ∀ x ∈ K, -x ∈ K → x = 0

def Positive (f : E →L[ℝ] ℝ) (K : Set E) := ∀ x ∈ K, x ≠ 0 → 0 < f x

variable {K : Set E}

theorem Pointed.separate (h : Pointed K) {x : E} (hx : x ∈ K) (hn : x ≠ 0) :
    ∃ f : E →L[ℝ] ℝ, (∀ y ∈ K, 0 ≤ f y) ∧ 0 < f x := by
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_point_closed h.convex h.closed
    (show -x ∉ K from fun hm ↦ hn (h.pointed x hx hm))
  have hz := hf 0 h.zero
  rw [map_zero] at hz
  rw [map_neg] at hu
  refine ⟨f,?_,by linarith⟩
  intro y hy
  by_contra! h'
  have hh := hf _ (h.smul (u / f y) (div_nonneg_of_nonpos hz.le h'.le) y hy)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h'.ne] at hh
  exact lt_irrefl _ hh

theorem Pointed.normalized (h : Pointed K) {x : E} (hx : x ∈ K) (hn : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ K ∩ sphere 0 1 := by
  refine ⟨h.smul _ (by positivity) x hx,?_⟩
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem Pointed.positive [ProperSpace E] (h : Pointed K) :
    ∃ f : E →L[ℝ] ℝ, Positive f K := by
  classical
  let I := {f : E →L[ℝ] ℝ // ∀ y ∈ K, 0 ≤ f y}
  let U := fun f : I ↦ {y | 0 < f.val y}
  have hh : K ∩ sphere 0 1 ⊆ ⋃ f : I, U f := by
    rintro x ⟨hx,hn⟩
    obtain ⟨f,hf,hu⟩ := h.separate hx (by
      intro he
      simp [he] at hn)
    exact mem_iUnion.mpr ⟨⟨f,hf⟩,hu⟩
  obtain ⟨s,hs⟩ := ((isCompact_sphere _ _).inter_left h.closed).elim_finite_subcover
    U (fun f ↦ isOpen_lt continuous_const f.val.continuous) hh
  refine ⟨∑ f ∈ s, f.val,fun x hx hn ↦ ?_⟩
  obtain ⟨f,hf,hp⟩ := mem_iUnion₂.mp (hs (h.normalized hx hn))
  change 0 < f.val (‖x‖⁻¹ • x) at hp
  rw [map_smul,smul_eq_mul] at hp
  rw [_root_.sum_apply]
  exact sum_pos' (fun g _ ↦ g.property x hx) ⟨f,hf,pos_of_mul_pos_right hp (by positivity)⟩

theorem Pointed.coercive [ProperSpace E] (h : Pointed K)
    {f : E →L[ℝ] ℝ} (hf : Positive f K) :
    ∃ c > (0:ℝ), ∀ x ∈ K, c * ‖x‖ ≤ f x := by
  by_cases hn : (K ∩ sphere 0 1).Nonempty
  · obtain ⟨z,hz,hm⟩ := ((isCompact_sphere _ _).inter_left h.closed).exists_isMinOn hn
      f.continuous.continuousOn
    refine ⟨f z,hf z hz.1 (by intro he; simpa [he] using hz.2),fun x hx ↦ ?_⟩
    by_cases he : x = 0
    · simp [he]
    have hp : f z ≤ f (‖x‖⁻¹ • x) := hm (h.normalized hx he)
    rw [map_smul,smul_eq_mul,← div_eq_inv_mul] at hp
    exact (le_div_iff₀ (norm_pos_iff.mpr he)).mp hp
  · refine ⟨1,one_pos,fun x hx ↦ ?_⟩
    have hz : x = 0 := Classical.byContradiction fun he ↦ hn ⟨_,h.normalized hx he⟩
    simp [hz]

#print axioms Pointed.positive
#print axioms Pointed.coercive
end
end KiwiLean.P5e.Squash