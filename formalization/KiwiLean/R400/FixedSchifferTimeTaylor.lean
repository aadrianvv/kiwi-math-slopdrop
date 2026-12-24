import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform quadratic remainder along a compact family of real time lines

Joint complex analyticity near the initial compact slice supplies a
uniform strip and a bounded second time derivative. Two mean-value
estimates along the same real parameter segment yield the quadratic
remainder, on both sides of zero. Instantiating this twice, with the
actual exterior function and its complex spatial derivative, gives
the Schiffer collar's required uniform C¹ matching estimate.
-/

namespace KiwiLean.R400.FixedSchifferTimeTaylor

open Complex Set Metric Filter
open scoped Topology
noncomputable section

def timePartial (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ F p (1,0)

private theorem timePartial_analytic {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (aF : AnalyticAt ℂ F p) : AnalyticAt ℂ (timePartial F) p := by
  let eval : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((1:ℂ),0)
  change AnalyticAt ℂ (eval ∘ fderiv ℂ F) p
  exact (eval.analyticAt _).comp aF.fderiv

theorem complex_slice_deriv {F : ℂ × ℂ → ℂ} {t z : ℂ}
    (aF : AnalyticAt ℂ F (t,z)) :
    HasDerivAt (fun u : ℂ => F (u,z)) (timePartial F (t,z)) t := by
  let g : ℂ→ℂ × ℂ := fun u => (u,z)
  have dg : HasDerivAt g (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  exact aF.differentiableAt.hasFDerivAt.comp_hasDerivAt t dg

theorem real_slice_deriv {F : ℂ × ℂ → ℂ} {t : ℝ} {z : ℂ}
    (aF : AnalyticAt ℂ F ((t:ℂ),z)) :
    HasDerivAt (fun u : ℝ => F ((u:ℂ),z)) (timePartial F ((t:ℂ),z)) t :=
  (complex_slice_deriv aF).comp_ofReal

/-- A two-sided, uniform quadratic Taylor remainder; no extension outside
the supplied analytic neighborhood of the time-zero slice is required. -/
theorem uniform_quadratic_time_remainder {F : ℂ × ℂ → ℂ} {K : Set ℂ}
    (compact : IsCompact K) (analytic : ∀ z∈K, AnalyticAt ℂ F (0,z)) :
    ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧ ∀ t : ℝ, |t|≤δ →
      ∀ z∈K, ‖F ((t:ℂ),z)-F (0,z)-(t:ℂ)*timePartial F (0,z)‖≤C*t^2 := by
  have near : ({(0:ℂ)} : Set ℂ) ×ˢ K ⊆ {p | AnalyticAt ℂ F p} := by
    rintro ⟨u,z⟩ ⟨hu,hz⟩
    have e : u=0 := hu
    subst u
    exact analytic z hz
  obtain ⟨U,V,oU,_,uMem,vMem,inside⟩ :=
    generalized_tube_lemma isCompact_singleton compact (isOpen_analyticAt ℂ F) near
  obtain ⟨r,rpos,rInside⟩ :=
    Metric.mem_nhds_iff.mp (oU.mem_nhds (uMem (mem_singleton (0:ℂ))))
  let δ := r/2
  have δpos : 0<δ := by dsimp [δ]; positivity
  let box := closedBall (0:ℂ) δ ×ˢ K
  have aBox : AnalyticOnNhd ℂ F box := by
    intro p hp
    have h0 : p.1∈closedBall (0:ℂ) δ := hp.1
    have h1 : dist p.1 0 < r := (mem_closedBall.mp h0).trans_lt (by dsimp [δ]; linarith)
    exact inside ⟨rInside h1, vMem hp.2⟩
  have aD1 : AnalyticOnNhd ℂ (timePartial F) box := fun p hp => timePartial_analytic (aBox p hp)
  have aD2 : AnalyticOnNhd ℂ (timePartial (timePartial F)) box :=
    fun p hp => timePartial_analytic (aD1 p hp)
  have compactBox : IsCompact box := (isCompact_closedBall (0:ℂ) δ).prod compact
  obtain ⟨M,hM⟩ := (compactBox.image_of_continuousOn aD2.continuousOn).isBounded.exists_norm_le
  let C := max M 0
  have Cp : 0≤C := le_max_right _ _
  have bounded (p : ℂ × ℂ) (hp : p∈box) : ‖timePartial (timePartial F) p‖≤C :=
    (hM _ ⟨p,hp,rfl⟩).trans (le_max_left _ _)
  refine ⟨δ,C,δpos,Cp,?_⟩
  intro t ht z hz
  have segment (s : ℝ) (hs : s∈Icc 0 1) : (((t*s:ℝ):ℂ),z)∈box := by
    refine ⟨?_,hz⟩
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans ht
  let P : ℝ→ℂ := fun s => timePartial F (((t*s:ℝ):ℂ),z)
  let G : ℝ→ℂ := fun s => F (((t*s:ℝ):ℂ),z) - (t*s) • P 0
  have ds (s : ℝ) : HasDerivAt (fun u : ℝ => t*u) t s := by
    simpa using (hasDerivAt_id s).const_mul t
  have dP (s : ℝ) (hs : s∈Icc 0 1) :
      HasDerivAt P (t • timePartial (timePartial F) (((t*s:ℝ):ℂ),z)) s :=
    (real_slice_deriv (aD1 _ (segment s hs))).scomp s (ds s)
  have db (s : ℝ) (hs : s∈Icc 0 1) :
      HasDerivAt G (t • (P s-P 0)) s := by
    have outer : HasDerivAt (fun u : ℝ => F (((t*u:ℝ):ℂ),z)) (t • P s) s :=
      (real_slice_deriv (aBox _ (segment s hs))).scomp s (ds s)
    have inner : HasDerivAt (fun u : ℝ => (t*u) • P 0) (t • P 0) s :=
      (ds s).smul_const (P 0)
    rw [smul_sub]
    exact HasDerivAt.sub outer inner
  have Pdiff (s : ℝ) (hs : s∈Icc 0 1) : ‖P s-P 0‖≤|t| * C := by
    have est := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (dP u hu).hasDerivWithinAt)
      (fun u hu => by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (bounded _ (segment u ⟨hu.1,hu.2.le⟩)) (abs_nonneg t))
      s hs
    rw [sub_zero] at est
    exact est.trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg t) Cp) hs.2)
  have outerEst : ‖G 1-G 0‖≤C*t^2 := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s hs => (db s hs).hasDerivWithinAt)
    intro s hs
    rw [norm_smul,Real.norm_eq_abs]
    calc
      |t| * ‖P s-P 0‖ ≤ |t| * (|t| * C) :=
        mul_le_mul_of_nonneg_left (Pdiff s ⟨hs.1,hs.2.le⟩) (abs_nonneg _)
      _ = C*t^2 := by rw [← mul_assoc,← sq, sq_abs]; ring
  have form : G 1-G 0 = F ((t:ℂ),z)-F (0,z)-(t:ℂ)*timePartial F (0,z) := by
    simp [G,P,Complex.real_smul]
    ring
  rwa [form] at outerEst

end
end KiwiLean.R400.FixedSchifferTimeTaylor
