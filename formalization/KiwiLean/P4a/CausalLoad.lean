import KiwiLean.P4a.WhiteGram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral

/-! Translate age-pairing certificates into inner products of causal loadings.
The time variable in the driving space is the absolute noise time. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

def past (f : ℝ → ℝ) (s x : ℝ) := (Ioi (0 : ℝ)).indicator f (s-x)

theorem past_mem {f : ℝ → ℝ} {a : ℝ} (hf : Measurable f) (hp : Pairing f f a)
    (s : ℝ) : MemLp (past f s) 2 volume := by
  have hm : Measurable (past f s) :=
    (hf.indicator measurableSet_Ioi).comp (measurable_const.sub measurable_id)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hi : Integrable ((Ioi (0:ℝ)).indicator (fun u ↦ f u * f u)) volume :=
    hp.integrable.integrable_indicator measurableSet_Ioi
  rw [show (fun x ↦ past f s x ^ 2) =
      (Ioi (0:ℝ)).indicator (fun u ↦ f u * f u) ∘ (fun x ↦ s-x) by
        funext x
        simp only [Function.comp_apply,past,Set.indicator]
        split <;> simp [pow_two]]
  exact (volume.measurePreserving_sub_left s).integrable_comp_of_integrable hi

theorem past_pair {f g : ℝ → ℝ} {t a : ℝ} (ht : 0 ≤ t)
    (hp : Pairing (fun u ↦ f (u+t)) g a) (s : ℝ) :
    (∫ x, past f (s+t) x * past g s x) = a := by
  rw [← integral_sub_left_eq_self _ volume s]
  have he (u : ℝ) : past f (s+t) (s-u) * past g s (s-u) =
      (Ioi (0:ℝ)).indicator (fun v ↦ f (v+t) * g v) u := by
    rw [past,past,sub_sub_cancel,show s+t-(s-u) = u+t by ring]
    by_cases h : 0 < u
    · simp [Set.indicator,h,add_pos_of_pos_of_nonneg h ht]
    simp [Set.indicator,h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi]
  exact hp.value

abbrev Driving := lp (fun _ : ℕ ↦ Lp ℝ 2 (volume : Measure ℝ)) 2

structure Causal where
  pulse : ℕ → ℝ → ℝ
  meas : ∀ n, Measurable (pulse n)
  finite : ∃ a : ℝ, CrossKernel pulse pulse 0 a

namespace Causal

theorem valid (f : Causal) (s : ℝ) (n : ℕ) : MemLp (past (f.pulse n) s) 2 volume := by
  obtain ⟨_,v,hv,_⟩ := f.finite
  exact past_mem (f.meas n) (by simpa only [add_zero] using hv n : Pairing _ _ (v n)) s

def coord (f : Causal) (s : ℝ) (n : ℕ) := (f.valid s n).toLp _

theorem coord_ae (f : Causal) (s : ℝ) (n : ℕ) :
    ⇑(f.coord s n) =ᵐ[volume] past (f.pulse n) s := MemLp.coeFn_toLp _

theorem coord_pair {f g : Causal} {t a : ℝ} (ht : 0 ≤ t) (s : ℝ) (n : ℕ)
    (hp : Pairing (fun u ↦ f.pulse n (u+t)) (g.pulse n) a) :
    ⟪f.coord (s+t) n, g.coord s n⟫ = a := by
  rw [L2.inner_def,← past_pair ht hp s]
  apply integral_congr_ae
  filter_upwards [f.coord_ae (s+t) n,g.coord_ae s n] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem finite_coord (f : Causal) (s : ℝ) : Memℓp (f.coord s) 2 := by
  obtain ⟨a,v,hv,hs⟩ := f.finite
  have he (n : ℕ) : ‖f.coord s n‖ ^ 2 = v n := by
    simpa only [add_zero,real_inner_self_eq_norm_sq] using
      coord_pair (f := f) (g := f) (le_refl 0) s n (hv n)
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,he] using hs.summable

def load (f : Causal) (s : ℝ) : Driving := ⟨f.coord s,f.finite_coord s⟩

theorem inner_load {f g : Causal} {t a : ℝ} (ht : 0 ≤ t) (s : ℝ)
    (h : CrossKernel f.pulse g.pulse t a) :
    ⟪f.load (s+t),g.load s⟫ = a := by
  obtain ⟨v,hv,hs⟩ := h
  refine (lp.hasSum_inner (𝕜 := ℝ) (f.load (s+t)) (g.load s)).unique ?_
  exact hs.congr_fun (fun n ↦ coord_pair (f := f) (g := g) ht s n (hv n))

#print axioms inner_load
end Causal
end
end KiwiLean.P4a
