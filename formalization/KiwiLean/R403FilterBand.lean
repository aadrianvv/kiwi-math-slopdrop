import KiwiLean.R403TwistedSpectrum
import KiwiLean.R403FilterRank

/-!
# R403 Part II §3: the difference-set rule for scalar Fourier filters

A band consists of finite linear combinations of characteristic functions
of finite positive measures carried by it. The conjugate product of two
bands is carried by their difference set. Rank-one lifting then applies a
scalar test on that difference set to arbitrary bounded mixed pairings.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace KiwiLean.R403.Cotlar

def tone (x t : ℝ) : ℂ := Complex.exp (↑t * ↑x * Complex.I)
def symbol (k : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t, k t * tone x t

lemma norm_tone (x t : ℝ) : ‖tone x t‖ = 1 := by simp [tone, ← Complex.ofReal_mul]

def band (A : Set ℝ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ {f | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ A) ∧ f = charFun μ}

theorem difference {A B D : Set ℝ} (hd : MeasurableSet D)
    (hs : ∀ x ∈ A, ∀ y ∈ B, y-x ∈ D)
    {f g : ℝ → ℂ} (hf : f ∈ band A) (hg : g ∈ band B) :
    (fun t ↦ conj (f t) * g t) ∈ band D := by
  induction hf using Submodule.span_induction with
  | zero => simp; exact (band D).zero_mem
  | add f f' _ _ h h' =>
    simp only [Pi.add_apply, map_add, add_mul]
    exact (band D).add_mem h h'
  | smul a f _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    exact (band D).smul_mem (conj a) h
  | mem f hf =>
    obtain ⟨μ,hμ,hA,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | zero => simp; exact (band D).zero_mem
    | add g g' _ _ h h' =>
      simp only [Pi.add_apply, mul_add]
      exact (band D).add_mem h h'
    | smul a g _ h =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]
      exact (band D).smul_mem a h
    | mem g hg =>
      obtain ⟨ν,hν,hB,rfl⟩ := hg
      let q := fun z : ℝ × ℝ ↦ z.2 - z.1
      have hq : Measurable q := by unfold q; fun_prop
      refine Submodule.subset_span ⟨(μ.prod ν).map q, inferInstance, ?_, ?_⟩
      · apply (ae_map_iff hq.aemeasurable (p := fun x ↦ x ∈ D) hd).mpr
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA,
          Measure.quasiMeasurePreserving_snd.ae hB] with z hx hy
        exact hs z.1 hx z.2 hy
      · funext t
        rw [← charFun_neg, charFun_apply_real, charFun_apply_real, charFun_apply_real,
          integral_map hq.aemeasurable (by fun_prop), ← integral_prod_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun z ↦ by
          dsimp only
          rw [← Complex.exp_add]
          congr 1
          simp only [q, Complex.ofReal_neg, Complex.ofReal_sub]
          ring

theorem band_filter {k : ℝ → ℂ} (hk : Integrable k) {c : ℂ} {A : Set ℝ}
    (hc : ∀ x ∈ A, symbol k x = c) {f : ℝ → ℂ} (hf : f ∈ band A) :
    Integrable (fun t ↦ k t * f t) ∧ (∫ t, k t * f t) = c * f 0 := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f g _ _ h h' =>
    simp only [Pi.add_apply, mul_add]
    exact ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩
  | smul a f _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]
    exact ⟨h.1.const_mul a, by rw [integral_const_mul, h.2]⟩
  | mem f hf =>
    obtain ⟨μ,hμ,hA,rfl⟩ := hf
    let F (t x : ℝ) := k t * tone x t
    have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
      refine (hk.norm.comp_fst μ).mono' ((hk.comp_fst μ).aestronglyMeasurable.mul
        (show Continuous (fun z : ℝ × ℝ ↦ tone z.2 z.1) by unfold tone; fun_prop).aestronglyMeasurable) ?_
      exact Eventually.of_forall fun z ↦ by simp only [Function.uncurry, F, norm_mul,
        norm_tone, mul_one, le_refl]
    have he (t : ℝ) : k t * charFun μ t = ∫ x, F t x ∂μ := by
      unfold F tone
      rw [charFun_apply_real, integral_const_mul]
    simp_rw [he]
    refine ⟨hi.integral_prod_left, ?_⟩
    rw [integral_integral_swap hi, charFun_zero]
    have h := integral_congr_ae (μ := μ) (f := fun x ↦ ∫ t, F t x)
      (g := fun _ ↦ c) (hA.mono fun x hx ↦ hc x hx)
    rw [h, integral_const, Complex.real_smul, mul_comm]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H]

/-- Difference-set filtering of mixed forms, with no regularity or rank
restriction on the test Y. -/
theorem mixed_filter {u v : ℝ → H} {k : ℝ → ℂ} {c : ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ t, ‖u t‖ = ‖u 0‖) (hv' : ∀ t, ‖v t‖ = ‖v 0‖)
    {A B D : Set ℝ} (hd : MeasurableSet D) (hs : ∀ x ∈ A, ∀ y ∈ B, y-x ∈ D)
    (hk : Integrable k) (hc : ∀ x ∈ D, symbol k x = c)
    (hf : ∀ z, (fun t ↦ ⟪z,u t⟫) ∈ band A)
    (hg : ∀ z, (fun t ↦ ⟪z,v t⟫) ∈ band B) (Y : H →L[ℂ] H) :
    (∫ t, k t * ⟪Y (u t),v t⟫) = c * ⟪Y (u 0),v 0⟫ := by
  apply operator_filter hu hv hu' hv' hk _ Y
  intro y z
  simpa only [inner_conj_symm] using
    (band_filter hk hc (difference hd hs (hf y) (hg z))).2

#print axioms difference
#print axioms mixed_filter

end KiwiLean.R403.Cotlar
