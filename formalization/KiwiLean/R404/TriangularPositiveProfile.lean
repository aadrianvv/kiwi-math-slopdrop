import KiwiLean.R404.TriangularWindowProfile
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! R404 §5: patch the compact windows by uniqueness of the literal
lattice limits. This proves a common smooth positive-volume profile
and convergence to its genuine iterated derivatives. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction ContDiff

namespace KiwiLean.R404.Triangular

theorem nearCritical_positive_profile_eq11 {σ : Type*} [Nonempty σ] {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam)
    {B : ℝ} (htail : SpatialFiniteTailBound P B)
    (hgood : ∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K)
    (eq10 : ∀ s a b, 0 < a → a < b → HasWindowEq10 (P s) a b) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x > 0, 0 ≤ f x) ∧
      (∀ s {a b : ℝ} (_ha : 0 < a) (_hab : a < b) (z : WindowTent a b),
        Tendsto (fun R : ℝ => finiteClusterAtomTest ((P s).p R) R (windowTentBCF z)) atTop
          (𝓝 (∫ x in Icc a b, tent z.1.1 z.1.2 x * f x))) ∧
      ∀ s j {a b : ℝ}, 0 < a → a < b →
        TendstoUniformlyOn (fun R x : ℝ =>
          windowMassValue ((P s).p R) R j ⌊R^volumeExponent*x⌋₊)
          (iteratedDeriv j f) atTop (Icc a b) := by
  classical
  have H (a b : ℝ) (ha : 0 < a) (hab : a < b) :=
    nearCritical_window_profile_eq11 ha hab P htail hgood (fun s => eq10 s a b ha hab)
  let W (a b : ℝ) (ha : 0 < a) (hab : a < b) : ℕ → Icc a b →ᵇ ℝ := (H a b ha hab).choose
  let s₀ : σ := Classical.choice inferInstance
  have va {x : ℝ} (hx : 0 < x) : 0 < x/2 := half_pos hx
  have vb {x : ℝ} (hx : 0 < x) : x/2 < x+1 := by linarith
  have vx {x : ℝ} (hx : 0 < x) : x ∈ Ioo (x/2) (x+1) :=
    ⟨by linarith,lt_add_one _⟩
  let F (j : ℕ) (x : ℝ) : ℝ :=
    if h : 0 < x then W (x/2) (x+1) (va h) (vb h) j ⟨x,Ioo_subset_Icc_self (vx h)⟩ else 0
  have agree {a b : ℝ} (ha : 0 < a) (hab : a < b) (j : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
      F j x = W a b ha hab j ⟨x,hx⟩ := by
    have pos : 0 < x := ha.trans_le hx.1
    simp only [F,dite_eq_left pos]
    exact tendsto_nhds_unique
      (((H (x/2) (x+1) (va pos) (vb pos)).choose_spec.2.2 s₀ j).tendsto_at ⟨x,Ioo_subset_Icc_self (vx pos)⟩)
      (((H a b ha hab).choose_spec.2.2 s₀ j).tendsto_at ⟨x,hx⟩)
  have derivative (j : ℕ) {x : ℝ} (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivAt (F j) (F (j+1) x) x := by
    have hi : x ∈ Ioo (x/2) (x+1) := vx hx
    let hab := vb hx
    rw [agree (va hx) hab (j+1) (Ioo_subset_Icc_self hi),← projIcc_of_mem hab.le (Ioo_subset_Icc_self hi)]
    have Hd := (H (x/2) (x+1) (va hx) hab).choose_spec.1 j x hi
    apply Hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.eventually_mem hi] with y hy
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hy)]
    exact agree (va hx) hab j (Ioo_subset_Icc_self hy)
  have iter (j : ℕ) : EqOn (iteratedDeriv j (F 0)) (F j) (Ioi 0) := by
    induction j with
    | zero => intro x _; simp only [iteratedDeriv_zero]
    | succ j ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hEq : iteratedDeriv j (F 0) =ᶠ[𝓝 x] F j :=
        (isOpen_Ioi.eventually_mem hx).mono (fun _ hy => ih hy)
      exact hEq.deriv_eq.trans (derivative j hx).deriv
  have smooth : ContDiffOn ℝ ∞ (F 0) (Ioi 0) := by
    apply contDiffOn_of_differentiableOn_deriv
    intro m _
    have hd : DifferentiableOn ℝ (F m) (Ioi 0) :=
      fun x hx => (derivative m hx).differentiableAt.differentiableWithinAt
    apply hd.congr
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioi).trans (iter m)
  have nonneg (x : ℝ) (hx : 0 < x) : 0 ≤ F 0 x := by
    let g (R : ℝ) := windowMassValue ((P s₀).p R) R 0 ⌊R^volumeExponent*x⌋₊
    have h : Tendsto g atTop (𝓝 (F 0 x)) := by
      rw [agree (va hx) (vb hx) 0 (Ioo_subset_Icc_self (vx hx))]
      exact (((H (x/2) (x+1) (va hx) (vb hx)).choose_spec.2.2 s₀ 0).tendsto_at
        ⟨x, Ioo_subset_Icc_self (vx hx)⟩)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg
  refine ⟨F 0,smooth,nonneg,?_,?_⟩
  · intro s a b ha hab z
    have h := (H a b ha hab).choose_spec.2.1 s z
    have eq : windowTentIntegral hab.le z (W a b ha hab 0) =
        ∫ x in Icc a b, tent z.1.1 z.1.2 x * F 0 x := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      change tent z.1.1 z.1.2 x * W a b ha hab 0 (projIcc a b hab.le x) =
        tent z.1.1 z.1.2 x * F 0 x
      rw [projIcc_of_mem hab.le hx,agree ha hab 0 hx]
    exact eq ▸ h
  · intro s j a b ha hab
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp ((H a b ha hab).choose_spec.2.2 s j) ε hε]
      with R h x hx
    rw [iter j (ha.trans_le hx.1),agree ha hab j hx]
    exact h ⟨x,hx⟩

#print axioms nearCritical_positive_profile_eq11

end KiwiLean.R404.Triangular

