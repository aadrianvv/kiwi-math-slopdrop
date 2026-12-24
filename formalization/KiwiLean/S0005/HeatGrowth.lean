import KiwiLean.S0005.HeatLaplacian
import KiwiLean.S0005.Scaling

/-! S0005. Jointly measurable families with polynomial growth on
bounded time intervals. The majorant has all Gaussian moments. -/
noncomputable section
namespace KiwiLean.S0005.Heat
open ProbabilityTheory MeasureTheory Filter Set
set_option autoImplicit false

abbrev Pair := ℝ × ℝ
def weight (p : Pair) : ℝ := 1 + |p.1| + |p.2|
theorem one_le_weight (p : Pair) : 1 ≤ weight p := by
  unfold weight
  linarith [abs_nonneg p.1,abs_nonneg p.2]

theorem integrable_weight (d : ℕ) :
    Integrable (fun p => weight p ^ d) normalPair := by
  have hi : MemLp id d (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have hf : MemLp Prod.fst d normalPair := hi.comp_measurePreserving measurePreserving_fst
  have hs : MemLp Prod.snd d normalPair := hi.comp_measurePreserving measurePreserving_snd
  have m : MemLp weight d normalPair :=
    ((memLp_const (1:ℝ)).add hf.norm).add hs.norm
  have h := m.integrable_norm_pow'
  have e (p : Pair) : ‖weight p‖ = weight p :=
    Real.norm_of_nonneg (zero_le_one.trans (one_le_weight _))
  simpa only [e] using h

def Growth (f : ℝ → Pair → ℂ) : Prop :=
  Measurable (Function.uncurry f) ∧ ∀ T : ℝ, 0 ≤ T →
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ r ∈ Icc 0 T, ∀ p, ‖f r p‖ ≤ C * weight p ^ d

variable {f g : ℝ → Pair → ℂ}
theorem Growth.const (a : ℂ) : Growth (fun _ _ => a) :=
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
      (pow_le_pow_right₀ (one_le_weight p) (by omega)) ha))
    ((u r hr p).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_weight p) (by omega)) hb)))

theorem Growth.mul (hf : Growth f) (hg : Growth g) : Growth (fun r p => f r p * g r p) := by
  refine ⟨hf.1.mul hg.1,?_⟩
  intro T t
  obtain ⟨a,m,ha,l⟩ := hf.2 T t
  obtain ⟨b,n,hb,u⟩ := hg.2 T t
  refine ⟨a*b,m+n,mul_nonneg ha hb,?_⟩
  intro r hr p
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (l r hr p) (u r hr p) (norm_nonneg _) ((norm_nonneg _).trans (l r hr p))

theorem Growth.wave (hf : Growth f) (m : ℕ) (k : ℤ) :
    Growth (fun r p => harmonic m k (f r p)) := by
  refine ⟨(measurable_harmonic m k).comp hf.1,?_⟩
  intro T t
  obtain ⟨a,d,ha,l⟩ := hf.2 T t
  refine ⟨a^m,d*m,pow_nonneg ha _,?_⟩
  intro r hr p
  rw [pow_mul,← mul_pow]
  exact (norm_harmonic_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (l r hr p) _)

theorem Growth.integrable (hf : Growth f) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (f r) normalPair := by
  obtain ⟨a,d,_,l⟩ := hf.2 r hr
  have m : Measurable (f r) := hf.1.comp (measurable_const.prodMk measurable_id)
  exact ((integrable_weight d).const_mul a).mono' m.aestronglyMeasurable
    (Eventually.of_forall (l r (right_mem_Icc.mpr hr)))

theorem Growth.joint (hf : Growth f) {T : ℝ} (ht : 0 ≤ T) :
    Integrable (Function.uncurry f) ((volume.restrict (Icc 0 T)).prod normalPair) := by
  obtain ⟨a,d,_,l⟩ := hf.2 T ht
  have g : Integrable (fun p : ℝ × Pair => a * weight p.2 ^ d)
      ((volume.restrict (Icc 0 T)).prod normalPair) :=
    ((integrable_weight d).const_mul a).comp_snd _
  apply g.mono' hf.1.aestronglyMeasurable
  have m : MeasurePreserving Prod.fst ((volume.restrict (Icc 0 T)).prod normalPair)
      (volume.restrict (Icc 0 T)) := measurePreserving_fst
  filter_upwards [m.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)] with p hp
  exact l _ hp _

#print axioms Growth.joint
end KiwiLean.S0005.Heat
