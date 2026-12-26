import KiwiLean.R400.RealSeamReflection
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

/-! No boundary fiber of a genuine holomorphic disk-valued local coordinate
contains a nonempty interval in a straight wall.  The local argument is a
Morera gluing with the constant on the *other* side; no differentiability on
the wall, inverse chart, or quantitative modulus is postulated. -/
namespace KiwiLean.R404.Triangular.Drive.FlatTrace
open Set Filter Metric
open scoped Topology
noncomputable section

theorem upper_seam_unique {f : ℂ → ℂ} {r : ℝ} (rp : 0 < r) (c : ℂ)
    (cont : ContinuousOn f (ball 0 r ∩ {z | 0 ≤ z.im}))
    (holo : ∀ z ∈ ball (0:ℂ) r, 0 < z.im → DifferentiableAt ℂ f z)
    (wall : ∀ z ∈ ball (0:ℂ) r, z.im = 0 → f z = c) :
    EqOn f (fun _ => c) (ball 0 r ∩ {z | 0 ≤ z.im}) := by
  let F : ℂ → ℂ := fun z => if 0 ≤ z.im then f z else c
  have up : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have continuity : ContinuousOn F (ball 0 r) := by
    apply ContinuousOn.if
    · intro z hz
      exact wall z hz.1 (frontier_le_subset_eq continuous_const Complex.continuous_im hz.2).symm
    · simpa only [up.closure_eq] using cont
    exact continuousOn_const
  have analytic := KiwiLean.R400.RealSeamReflection.differentiableOn_off_real_seam
    isOpen_ball continuity (by
      intro z hz away
      rcases lt_or_gt_of_ne away with lo | hi
      · have near : ∀ᶠ w : ℂ in 𝓝 z, w.im < 0 :=
          (isOpen_lt Complex.continuous_im continuous_const).mem_nhds lo
        have eq : F =ᶠ[𝓝 z] fun _ => c := near.mono fun w h => by simp [F,not_le_of_gt h]
        exact (differentiableAt_const c).congr_of_eventuallyEq eq
      · have near : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
          (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi
        have eq : F =ᶠ[𝓝 z] f := near.mono fun w h => by simp [F,h.le]
        exact (holo z hz hi).congr_of_eventuallyEq eq)
  let a := -(r/2:ℝ) * Complex.I
  have a_norm : ‖a‖ = r/2 := by
    simp [a,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have a_mem : a ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (a_norm.trans_lt (half_lt_self rp))
  have a_neg : a.im < 0 := by
    simpa [a] using neg_neg_of_pos (half_pos rp)
  have near : ∀ᶠ w : ℂ in 𝓝 a, w.im < 0 :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds a_neg
  have eq : F =ᶠ[𝓝 a] fun _ => c := near.mono fun w h => by simp [F,not_le_of_gt h]
  have all := (analytic.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball (0:ℂ) r).isPreconnected a_mem eq
  intro z hz
  have here := all hz.1
  simpa [F,show 0≤z.im from hz.2] using here

theorem no_unit_flat_wall {f : ℂ → ℂ} {r : ℝ} (rp : 0 < r) {c : ℂ} (unit : ‖c‖=1)
    (cont : ContinuousOn f (ball 0 r ∩ {z | 0 ≤ z.im}))
    (holo : ∀ z ∈ ball (0:ℂ) r, 0 < z.im → DifferentiableAt ℂ f z)
    (interior : ∀ z ∈ ball (0:ℂ) r, 0 < z.im → ‖f z‖<1) :
    ∃ z ∈ ball (0:ℂ) r, z.im=0 ∧ f z ≠ c := by
  by_contra! h
  have e := upper_seam_unique rp c cont holo h
  let a := (r/2:ℝ)*Complex.I
  have p : 0 < a.im := by simpa [a] using half_pos rp
  have m : a ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff]; simpa [a,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
      using half_lt_self rp
  have same := e (show a∈ball (0:ℂ) r ∩ {z | 0≤z.im} from ⟨m,p.le⟩)
  have st := interior a m p
  rw [same,unit] at st
  exact lt_irrefl _ st

#print axioms upper_seam_unique
#print axioms no_unit_flat_wall
end
end KiwiLean.R404.Triangular.Drive.FlatTrace

