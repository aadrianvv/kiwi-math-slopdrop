import KiwiLean.R404.TriangularReservoirArmMoments
import Mathlib.Data.Int.Interval

/-! R404: exact integer square size and the literal t^(91/48) first
moment bound in FISHER (6), starting from an ordinary one-arm upper
bound and agreement outside the central resampling box. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def boxAround (z : Site) (r : ℕ) : Set Site :=
  {x | latticeDist z x ≤ r}

theorem boxAround_eq_prod (z : Site) (r : ℕ) :
    boxAround z r = Icc (z.1-r) (z.1+r) ×ˢ Icc (z.2-r) (z.2+r) := by
  ext x
  change max (x.1-z.1).natAbs (x.2-z.2).natAbs ≤ r ↔
    ((z.1-(r : ℤ) ≤ x.1 ∧ x.1 ≤ z.1+r) ∧ (z.2-(r : ℤ) ≤ x.2 ∧ x.2 ≤ z.2+r))
  omega

theorem finite_boxAround (z : Site) (r : ℕ) : (boxAround z r).Finite := by
  rw [boxAround_eq_prod]
  exact (finite_Icc _ _).prod (finite_Icc _ _)

theorem ncard_boxAround (z : Site) (r : ℕ) : (boxAround z r).ncard = (2*r+1)^2 := by
  rw [boxAround_eq_prod, Set.ncard_prod]
  have h (a : ℤ) : (Icc (a-(r : ℤ)) (a+r)).ncard = 2*r+1 := by
    have he : Icc (a-(r : ℤ)) (a+r) = (Finset.Icc (a-(r : ℤ)) (a+r) : Set ℤ) := by simp
    rw [he, Set.ncard_coe_finset, Int.card_Icc]
    omega
  rw [h,h,pow_two]

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

/-- Standard FISHER (6) scale. Here t≥20 ensures the integer arm length
⌊t/10⌋ is at least t/20. Only the ordinary one-arm probabilistic estimate
and the actual core-local coupling remain inputs. -/
theorem wiredLoss_mean_le_scale {i : ι} {t : ℕ} (ht : 20 ≤ t) (center : Site)
    (hInterior : G.interior i ⊆ boxAround center t)
    (hBoundary : ∀ b ∈ G.boundary i, t/2 ≤ latticeDist center b)
    (p : Set.Icc (0 : ℝ) 1) (γ : Measure ((G.interior i → Bool) × (G.interior i → Bool)))
    [IsProbabilityMeasure γ] (hfirst : Measure.map Prod.fst γ = G.interiorLaw i p)
    (hag : ∀ᵐ w ∂γ, ∀ a : G.interior i, a.val ∉ boxAround center (t/4) → w.1 a = w.2 a)
    {K : ℝ} (hK : 0 ≤ K)
    (harm : ∀ x ∈ G.interior i, (siteLaw p).real (fullPlaneArm x (t/10)) ≤
      K * ((t/10 : ℕ) : ℝ) ^ (-armExponent)) :
    (∫ w, (G.wiredMass i w.1 : ℝ) - (G.wiredMass i w.2 : ℝ) ∂γ) ≤
      (9 * K * (20 : ℝ) ^ armExponent) * (t : ℝ) ^ volumeExponent := by
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hL : (t : ℝ)/20 ≤ ((t/10 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
    exact_mod_cast (show t ≤ (t/10)*20 by omega)
  have hdesc : ((t/10 : ℕ) : ℝ) ^ (-armExponent) ≤ ((t : ℝ)/20) ^ (-armExponent) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hL (by norm_num [armExponent])
  have hbox := finite_boxAround center t
  have hcard : ((G.interior i).ncard : ℝ) ≤ 9*(t : ℝ)^2 := by
    have hn := Set.ncard_le_ncard hInterior hbox
    rw [ncard_boxAround] at hn
    calc
      _ ≤ (2*(t : ℝ)+1)^2 := by exact_mod_cast hn
      _ ≤ (3*(t : ℝ))^2 := by
        have h₁ : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have hu := G.wiredLoss_mean_le_oneArm (hbox.subset hInterior) p γ hfirst hag
    (inner := t/4) (outer := t/2) (L := t/10)
    (fun _ hx => hx) hBoundary (by omega) harm
  refine hu.trans ?_
  calc
    _ ≤ (9*(t : ℝ)^2) * (K * ((t : ℝ)/20) ^ (-armExponent)) :=
      mul_le_mul hcard (mul_le_mul_of_nonneg_left hdesc hK) (by positivity) (by positivity)
    _ = (9 * K * (20 : ℝ) ^ armExponent) *
        ((t : ℝ) ^ (2 : ℝ) * (t : ℝ) ^ (-armExponent)) := by
      rw [Real.rpow_two, Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 20),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 20), div_inv_eq_mul]
      ring
    _ = _ := by
      rw [← Real.rpow_add htpos]
      norm_num [armExponent,volumeExponent]

#print axioms ncard_boxAround
#print axioms wiredLoss_mean_le_scale

end ReservoirGeometry
end KiwiLean.R404.Triangular
