import KiwiLean.R191.Macbeath
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp

/-! # R191 §2: the translated body and its one-sided polar

The polar of the translated container is generally not symmetric.
Separation at a point outside the body gives the one-sided bipolar
statement needed to inscribe the dual cross-polytope.
-/
set_option autoImplicit false

open MeasureTheory Set
open scoped InnerProductSpace Topology

noncomputable section
namespace KiwiLean.R191

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {K D : Set (Ambient d)}

def support (K : Set (Ambient d)) (ξ : Ambient d) : ℝ :=
  sSup ((fun x => ⟪x, ξ⟫_ℝ) '' K)

def polar (D : Set (Ambient d)) : Set (Ambient d) :=
  {ξ | ∀ w ∈ D, ⟪w, ξ⟫_ℝ ≤ 1}

def centered (K : Set (Ambient d)) (z : Ambient d) : Set (Ambient d) :=
  {w | w + z ∈ K}

theorem continuous_support (hK : IsCompact K) : Continuous (support K) :=
  hK.continuous_sSup (f := fun ξ x => ⟪x, ξ⟫_ℝ) (continuous_snd.inner continuous_fst)

theorem inner_le_support (hK : IsCompact K) {x : Ambient d} (hx : x ∈ K) (ξ : Ambient d) :
    ⟪x, ξ⟫_ℝ ≤ support K ξ :=
  le_csSup (hK.image (continuous_id.inner continuous_const)).bddAbove ⟨x, hx, rfl⟩

theorem support_le (hne : K.Nonempty) {ξ : Ambient d} {c : ℝ}
    (h : ∀ x ∈ K, ⟪x, ξ⟫_ℝ ≤ c) : support K ξ ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem support_attained (hK : IsCompact K) (hne : K.Nonempty) (ξ : Ambient d) :
    ∃ x ∈ K, support K ξ = ⟪x, ξ⟫_ℝ := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (f := fun w => ⟪w, ξ⟫_ℝ)
    (continuous_id.inner continuous_const).continuousOn
  exact ⟨x, hx, le_antisymm (support_le hne fun _ hw => hmax hw)
    (inner_le_support hK hx ξ)⟩

theorem support_smul (hK : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 ≤ r)
    (ξ : Ambient d) : support K (r • ξ) = r * support K ξ := by
  refine le_antisymm (support_le hne ?_) ?_
  · intro x hx
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_support hK hx ξ) hr
  · obtain ⟨x, hx, he⟩ := support_attained hK hne ξ
    rw [he, ← real_inner_smul_right]
    exact inner_le_support hK hx _

theorem polar_eq_sublevel (hK : IsCompact K) (hne : K.Nonempty) :
    polar K = {ξ | support K ξ ≤ 1} := by
  ext ξ
  exact ⟨fun h => support_le hne h, fun h _ hw => (inner_le_support hK hw ξ).trans h⟩

theorem centered_eq_image (K : Set (Ambient d)) (z : Ambient d) :
    centered K z = (fun x => x - z) '' K := by
  ext w
  constructor
  · intro hw
    exact ⟨w + z, hw, add_sub_cancel_right _ _⟩
  · rintro ⟨x, hx, rfl⟩
    exact show x - z + z ∈ K from by simpa using hx

theorem isCompact_centered (hK : IsCompact K) (z : Ambient d) : IsCompact (centered K z) := by
  rw [centered_eq_image]
  exact hK.image (continuous_id.sub continuous_const)

theorem convex_centered (hK : Convex ℝ K) (z : Ambient d) : Convex ℝ (centered K z) := by
  intro x hx y hy a b ha hb hab
  change a • x + b • y + z ∈ K
  have hc := hK (show x + z ∈ K from hx) (show y + z ∈ K from hy) ha hb hab
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at hc
  exact hc

theorem zero_mem_interior_centered {z : Ambient d} (hz : z ∈ interior K) :
    (0 : Ambient d) ∈ interior (centered K z) := by
  apply mem_interior_iff_mem_nhds.mpr
  have hc : Continuous (fun w : Ambient d => w + z) := continuous_id.add continuous_const
  exact hc.continuousAt.preimage_mem_nhds
    (by simpa using (mem_interior_iff_mem_nhds.mp hz))

theorem support_centered (hK : IsCompact K) (hne : K.Nonempty) (z ξ : Ambient d) :
    support (centered K z) ξ = support K ξ - ⟪z, ξ⟫_ℝ := by
  obtain ⟨x, hx, he⟩ := support_attained hK hne ξ
  have hx' : x - z ∈ centered K z := by simpa [centered] using hx
  refine le_antisymm (support_le ⟨_, hx'⟩ ?_) ?_
  · intro w hw
    have hu := inner_le_support hK (show w + z ∈ K from hw) ξ
    rwa [inner_add_left, ← le_sub_iff_add_le] at hu
  · rw [he, ← inner_sub_left]
    exact inner_le_support (isCompact_centered hK z) hx' ξ

theorem volume_macbeath_centered (K : Set (Ambient d)) (z : Ambient d) :
    volume (macbeath K z) = volume (macbeath (centered K z) 0) := by
  have eq : macbeath (centered K z) 0 = (fun w => w + z) ⁻¹' macbeath K z := by
    ext w
    simp only [macbeath, centered, mem_ofPred_eq, mem_preimage]
    rw [show (0 : Ambient d) + 0 - w + z = z + z - (w + z) by abel]
  rw [eq, measure_preimage_add_right]

/-- Compactness uses interiority of the origin, not symmetry of `D`. -/
theorem isCompact_polar (hD : IsCompact D) (h0 : (0 : Ambient d) ∈ interior D) :
    IsCompact (polar D) := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp h0)
  have hc : IsClosed (polar D) := by
    rw [polar_eq_sublevel hD ⟨_, interior_subset h0⟩]
    exact isClosed_le (continuous_support hD) continuous_const
  refine (isCompact_closedBall (0 : Ambient d) r⁻¹).of_isClosed_subset hc ?_
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases he : ξ = 0
  · rw [he, norm_zero]
    exact (inv_pos.mpr hr).le
  have hξp := norm_pos_iff.mpr he
  have hw : (r / ‖ξ‖) • ξ ∈ D := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hξp), div_mul_cancel₀ _ hξp.ne']
  have hu := hξ _ hw
  rw [real_inner_smul_self_left, ← mul_assoc, div_mul_cancel₀ _ hξp.ne'] at hu
  rw [← one_div, le_div_iff₀ hr, mul_comm]
  exact hu

theorem polar_contains_ball (hD : IsCompact D) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : Ambient d) r ⊆ polar D := by
  obtain ⟨R, hR⟩ := hD.exists_bound_of_continuousOn continuous_id.continuousOn
  let T := max R 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨T⁻¹, inv_pos.mpr hT, ?_⟩
  intro ξ hξ w hw
  rw [Metric.mem_closedBall, dist_zero_right] at hξ
  have hw' : ‖w‖ ≤ T := (hR w hw).trans (le_max_left _ _)
  exact (real_inner_le_norm w ξ).trans ((mul_le_mul hw' hξ (norm_nonneg _) hT.le).trans_eq
    (mul_inv_cancel₀ hT.ne'))

/-- The non-symmetric bipolar implication, via strict separation and Riesz. -/
theorem mem_of_forall_polar (hD : IsClosed D) (hc : Convex ℝ D) (h0 : (0 : Ambient d) ∈ D)
    {w : Ambient d} (hw : ∀ ξ ∈ polar D, ⟪w, ξ⟫_ℝ ≤ 1) : w ∈ D := by
  by_contra hn
  obtain ⟨l, u, hl, hu⟩ := geometric_hahn_banach_closed_point hc hD hn
  have hu0 : 0 < u := by simpa using (hl 0 h0)
  let ξ := u⁻¹ • (InnerProductSpace.toDual ℝ (Ambient d)).symm l
  have he (x : Ambient d) : ⟪x, ξ⟫_ℝ = u⁻¹ * l x := by
    rw [real_inner_comm, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have hp : ξ ∈ polar D := by
    intro x hx
    rw [he, inv_mul_le_iff₀ hu0, mul_one]
    exact (hl _ hx).le
  have hh := hw _ hp
  rw [he, inv_mul_le_iff₀ hu0, mul_one] at hh
  exact hu.not_ge hh

end KiwiLean.R191
end
