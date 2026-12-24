import KiwiLean.R400.BESlitDiskInverse
import KiwiLean.R400.BEModelInverse

/-!
# The reflected disk coordinate on the two-sided model

The continuous inverse on the upper closed half maps the horizontal
base to a real interval. Schwarz reflection therefore applies on the
whole open model; no differentiability on the seam is prescribed.
-/

namespace KiwiLean.R400.BEReflectedDisk

open Complex Set BEClosedInverse FixedMuBarrier FixedMuDomain
open ReflectedSlit BEFiniteFrontier BECuspCharts UpperExtremal
open BESlitDiskInverse BEModelInverse RealSeamReflection
open scoped ComplexConjugate

noncomputable section

def top (G : ℂ → ℂ) (z : ℂ) : ℂ := branch (G (2*z))
def coord (G : ℂ → ℂ) : ℂ → ℂ := reflectReal (top G)

variable {a : ℝ} {φ : NormalizedQuadrilateral a} {G : ℂ → ℂ} (d : Data a φ G)

include d

private theorem top_cont : ContinuousOn (top G) (closedModel ∩ {z | 0 ≤ z.im}) := by
  have maps : MapsTo (fun z : ℂ => 2*z) (closedModel ∩ {z | 0 ≤ z.im}) closedEpigraph :=
    fun _ hz => double_closed hz.1 hz.2
  exact branch_continuous.comp (d.continuous.comp (continuousOn_const.mul continuousOn_id) maps)
    (d.toUpper.comp maps)

private theorem top_real {z : ℂ} (hz : z ∈ closedModel) (h : z.im = 0) : (top G z).im = 0 := by
  obtain ⟨real, lo, hi⟩ := base_pre d hz h
  exact branch_real real lo hi

theorem coord_cont : ContinuousOn (coord G) closedModel := by
  have closed : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have down : closure {z : ℂ | ¬ 0 ≤ z.im} ⊆ {z | z.im ≤ 0} :=
    closure_minimal (fun _ hz => (lt_of_not_ge hz).le)
      (isClosed_le Complex.continuous_im continuous_const)
  change ContinuousOn (fun z => if 0 ≤ z.im then top G z else conj (top G (conj z))) closedModel
  apply ContinuousOn.if
  · intro z hz
    have him : z.im = 0 := (frontier_le_subset_eq continuous_const Complex.continuous_im hz.2).symm
    rw [conj_eq_iff_im.mpr him, conj_eq_iff_im.mpr (top_real d hz.1 him)]
  · simpa only [closed.closure_eq] using top_cont d
  · apply continuous_conj.comp_continuousOn
    apply (top_cont d).comp continuous_conj.continuousOn
    intro z hz
    refine ⟨closed_conj hz.1, ?_⟩
    change 0 ≤ (conj z).im
    simpa only [Complex.conj_im, neg_nonneg] using (show z.im ≤ 0 from down hz.2)

theorem coord_analytic : AnalyticOnNhd ℂ (coord G) modelDomain := by
  refine analyticOnNhd_reflectReal model_open model_conj
    ((top_cont d).mono (inter_subset_inter_left _ model_subset_closed)) ?_ ?_
  · intro z hz pos
    have h := double_open hz pos
    have ag : AnalyticAt ℂ (fun w : ℂ => G (2*w)) z :=
      (d.analytic _ h).comp (analyticAt_const.mul analyticAt_id)
    exact ((branch_analytic (show 0 < (G (2*z)).im from d.inside h)).comp (f := fun w => G (2*w)) (x := z) ag).differentiableAt
  · exact fun _ hz => top_real d (model_subset_closed hz)

omit d in
private theorem fold (G : ℂ → ℂ) (z : ℂ) :
    ∃ w : ℂ, (w = z ∨ w = conj z) ∧ 0 ≤ w.im ∧
      ‖coord G z‖ = ‖top G w‖ ∧ (coord G z).re = (top G w).re := by
  rcases le_or_gt 0 z.im with up | down
  · exact ⟨z, Or.inl rfl, up, by rw [coord, reflectReal_eq_of_nonneg up],
      by rw [coord, reflectReal_eq_of_nonneg up]⟩
  · exact ⟨conj z, Or.inr rfl, by rw [conj_im]; linarith,
      by rw [coord, reflectReal_eq_of_neg down, norm_conj],
      by rw [coord, reflectReal_eq_of_neg down, conj_re]⟩

theorem coord_bounded {z : ℂ} (hz : z ∈ closedModel) : ‖coord G z‖ ≤ 1 := by
  obtain ⟨w, hw, pos, norm, _⟩ := fold G z
  have mem : w ∈ closedModel := hw.elim (fun h => h.symm ▸ hz) (fun h => h.symm ▸ closed_conj hz)
  rw [norm]
  exact norm_branch_le (d.toUpper (double_closed mem pos))

theorem coord_disk {z : ℂ} (hz : z ∈ modelDomain) : ‖coord G z‖ < 1 := by
  obtain ⟨w, hw, pos, norm, _⟩ := fold G z
  have mem : w ∈ modelDomain := hw.elim (fun h => h.symm ▸ hz) (fun h => h.symm ▸ model_conj hz)
  rw [norm]
  exact (branch_interior (d.toUpper (double_closed (model_subset_closed mem) pos))
    (slit_pre d mem pos)).1

theorem coord_wall {z : ℂ} (hz : z ∈ closedModel)
    (edge : z.re = 0 ∨ z.re = 1 ∨ (involution z).re = 1) :
    ‖coord G z‖ = 1 ∧ ∃ x : ℝ, 1 ≤ |x| ∧ (coord G z).re = x⁻¹ ∧
      x ≠ -a ∧ (z.re = 0 ↔ x < -a) := by
  obtain ⟨w, hw, pos, norm, re⟩ := fold G z
  have mem : w ∈ closedModel := hw.elim (fun h => h.symm ▸ hz) (fun h => h.symm ▸ closed_conj hz)
  have rw' : w.re = z.re := by rcases hw with rfl | rfl <;> rfl
  have iw : (involution w).re = (involution z).re := by
    rcases hw with rfl | rfl
    · rfl
    · exact inv_conj _
  obtain ⟨hr, large, ne, side⟩ := wall_pre d mem pos (by rwa [rw', iw])
  obtain ⟨unit, value⟩ := branch_boundary hr large
  rw [norm, re, ← rw']
  exact ⟨unit, _, large, value, ne, side⟩

end
end KiwiLean.R400.BEReflectedDisk
