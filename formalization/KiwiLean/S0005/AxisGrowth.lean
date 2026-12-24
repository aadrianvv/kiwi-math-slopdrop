import KiwiLean.S0005.AxisSlice

/-! # Polynomial bounds with a Gaussian vector as argument

An envelope uniform on compact time intervals supports the integral
in both orders. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

variable {N : ℕ}

def envelope (v : Space N) := 1 + ‖v‖
theorem one_le_envelope (v : Space N) : 1 ≤ envelope v := le_add_of_nonneg_right (norm_nonneg _)

theorem integrable_envelope (m : ℕ) :
    Integrable (fun v => envelope v ^ m) (normal N) := by
  have g : MemLp id m (normal N) := IsGaussian.memLp_id _ _ (by simp)
  have f : MemLp envelope m (normal N) := (memLp_const (1:ℝ)).add g.norm
  have e (v : Space N) : ‖envelope v‖ = envelope v :=
    Real.norm_of_nonneg (zero_le_one.trans (one_le_envelope _))
  simpa only [e] using f.integrable_norm_pow'

def Growth (f : ℝ → Space N → ℂ) : Prop :=
  Measurable (Function.uncurry f) ∧ ∀ T : ℝ, 0 ≤ T →
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ r ∈ Icc 0 T, ∀ p, ‖f r p‖ ≤ C * envelope p ^ d

variable {f g : ℝ → Space N → ℂ}
theorem Growth.const (a : ℂ) : Growth (N := N) (fun _ _ => a) :=
  ⟨measurable_const,fun _ _ => ⟨‖a‖,0,norm_nonneg _,by simp⟩⟩

theorem Growth.add (hf : Growth f) (hg : Growth g) : Growth (fun r p => f r p + g r p) := by
  refine ⟨hf.1.add hg.1,?_⟩
  intro T t
  obtain ⟨a,m,ha,l⟩ := hf.2 T t
  obtain ⟨b,n,hb,u⟩ := hg.2 T t
  refine ⟨a+b,m+n,add_nonneg ha hb,?_⟩
  intro r hr p
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add
    ((l r hr p).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_envelope p) (by omega)) ha))
    ((u r hr p).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_envelope p) (by omega)) hb)))

theorem Growth.mul (hf : Growth f) (hg : Growth g) : Growth (fun r p => f r p * g r p) := by
  refine ⟨hf.1.mul hg.1,?_⟩
  intro T t
  obtain ⟨a,m,ha,l⟩ := hf.2 T t
  obtain ⟨b,n,hb,u⟩ := hg.2 T t
  refine ⟨a*b,m+n,mul_nonneg ha hb,?_⟩
  intro r hr p
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (l r hr p) (u r hr p) (norm_nonneg _) ((norm_nonneg _).trans (l r hr p))

theorem Growth.integrable (hf : Growth f) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (f r) (normal N) := by
  obtain ⟨a,d,_,l⟩ := hf.2 r hr
  have m : Measurable (f r) := hf.1.comp (measurable_const.prodMk measurable_id)
  exact ((integrable_envelope d).const_mul a).mono' m.aestronglyMeasurable
    (Eventually.of_forall (l r (right_mem_Icc.mpr hr)))

theorem Growth.joint (hf : Growth f) {T : ℝ} (ht : 0 ≤ T) :
    Integrable (Function.uncurry f) ((volume.restrict (Icc 0 T)).prod (normal N)) := by
  obtain ⟨a,d,_,l⟩ := hf.2 T ht
  have g : Integrable (fun p : ℝ × Space N => a * envelope p.2 ^ d)
      ((volume.restrict (Icc 0 T)).prod (normal N)) :=
    ((integrable_envelope d).const_mul a).comp_snd _
  apply g.mono' hf.1.aestronglyMeasurable
  have m : MeasurePreserving Prod.fst ((volume.restrict (Icc 0 T)).prod (normal N))
      (volume.restrict (Icc 0 T)) := measurePreserving_fst
  filter_upwards [m.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)] with p hp
  exact l _ hp _

theorem Growth.sub (hf : Growth f) (hg : Growth g) : Growth (fun r p => f r p - g r p) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((Growth.const (-1)).mul hg)

theorem Growth.pow (hf : Growth f) (m : ℕ) : Growth (fun r p => f r p ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact Growth.const _
  | succ m ih => simp only [pow_succ]; exact ih.mul hf

theorem Growth.bounded (m : Measurable (Function.uncurry f)) (C : ℝ)
    (b : ∀ r p, ‖f r p‖ ≤ C) : Growth f := by
  refine ⟨m,fun _ _ => ⟨C,0,(norm_nonneg _).trans (b 0 0),?_⟩⟩
  intro r _ p
  simpa using b r p

#print axioms Growth.joint
end KiwiLean.S0005.Axis.Polar
