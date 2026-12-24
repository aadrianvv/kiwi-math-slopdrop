import KiwiLean.R007.CuspSandwich
import KiwiLean.P4b.PersistenceRate

/-! # Time-scaled Slepian comparison for persistence exponents -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Classical Topology

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {G : ℝ → Ω → ℝ} {Y : ℝ → Ω' → ℝ}

theorem rate_slepian {u a b : ℝ} (hu : 0 < u)
    (hg : IsGaussianProcess G P) (hm : ∀ t, Measurable (G t))
    (hz : ∀ t, (∫ w, G t w ∂P) = 0)
    (hc : ∀ᵐ w ∂P, Continuous (fun t => G t w))
    (hy : IsGaussianProcess Y Q) (hn : ∀ t, Measurable (Y t))
    (hw : ∀ t, (∫ w, Y t w ∂Q) = 0)
    (hd : ∀ᵐ w ∂Q, Continuous (fun t => Y t w))
    (hr : KiwiLean.P4b.HasRate (fun w t => G t w) P a)
    (hs : KiwiLean.P4b.HasRate (fun w t => Y t w) Q b)
    (hv : ∀ t, cov[G t,G t; P] = cov[Y (u*t),Y (u*t); Q])
    (he : ∀ s t, cov[G s,G t; P] ≤ cov[Y (u*s),Y (u*t); Q]) :
    u*b ≤ a := by
  have := hg.isProbabilityMeasure
  have := hy.isProbabilityMeasure
  rw [←one_mul u]
  apply KiwiLean.P4b.rate_of_grid hu zero_le_one hm hc hn hd hr hs
  intro r _
  rw [Real.rpow_one]
  let t (i : ↥r) := (i:ℝ)
  let v (i : ↥r) := u*t i
  have hg' := centered_grid (K:=fun a b => cov[G a,G b; P]) hg hz (fun _ _ => rfl) t
  have hy' := centered_grid (K:=fun a b => cov[Y a,Y b; Q]) hy hw (fun _ _ => rfl) v
  have hh := slepian_barrier hg' hy' (fun i => hv i) (fun i j => he i j) (fun _ => 0)
  rw [←orthant_law (gaussian_grid hg _).aemeasurable,←orthant_law (gaussian_grid hy _).aemeasurable] at hh
  exact hh

#print axioms rate_slepian
end KiwiLean.R007.Gaussian
