import KiwiLean.R404.TriangularPivotalThreeCost
import KiwiLean.R404.TriangularArmBootstrap

/-!
# Four arms suffice for both colors of the local power bounds

The coefficient cost is cubic. It is fixed from the critical
envelope *before* choosing the perturbation radius. At scale x the
tests used here require point estimates only through scale x/2.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open KiwiLean.R398.Arm MeasureTheory Set Real
noncomputable section

def FourPower (p : Icc (0:ℝ) 1) (r K : ℝ) : Prop :=
  ∀ x : Site, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ 2*r →
    (siteLaw p).real {ω | FourBox ω x k} ≤ K*(k:ℝ)^(-(5/4:ℝ))

def tripleCoeff (M D K : ℝ) := (completeCoeff M D K)^3

variable {p q : Icc (0:ℝ) 1} {r K M D : ℝ}

theorem FourPower.flip (four : FourPower p r K) : FourPower (unitInterval.symm p) r K :=
  fun x k hk kr => (four_flip_prob p x k).trans (four x k hk kr)

theorem FourPower.mono (four : FourPower p r K) {u : ℝ} (ur : u ≤ r) : FourPower p u K :=
  fun x k hk ku => four x k hk (by linarith only [ur,ku])

theorem tripleCoeff_ge (hk : 1 ≤ K) (M D : ℝ) : K ≤ tripleCoeff M D K := by
  have cmp := completeCoeff_ge M D K
  exact cmp.trans (le_self_pow₀ (hk.trans cmp) (by norm_num : (3:ℕ) ≠ 0))

theorem halfArm.annCost (h : halfArm p r M) (env : CriticalEnvelope M D)
    {s t : ℕ} (hs : 2 ≤ s) (st : s ≤ t) (tr : (t:ℝ) ≤ 2*r) (K : ℝ) :
    (siteLaw p).real {ω | OpenAnnulus ω 0 s t} ≤
      completeCoeff M D K*((s:ℝ)/(t:ℝ))^armExponent := by
  rcases le_total (critical:ℝ) (p:ℝ) with cp|pc
  · exact env.annular le_rfl cp h hs st tr
  have prior : halfArm critical r M :=
    fun u hu _ => (env.prior u hu).trans (by linarith)
  exact env.annular pc le_rfl prior hs st tr

theorem FourPower.toMulti (four : FourPower p r K) (env : CriticalEnvelope M D)
    (hk : 1 ≤ K) (white : halfArm p r M) (black : halfArm (unitInterval.symm p) r M) :
    MultiPower p r (tripleCoeff M D K) := by
  refine ⟨?_,?_⟩
  · intro x k h l
    exact (four x k h l).trans (mul_le_mul_of_nonneg_right
      (tripleCoeff_ge hk M D) (by positivity))
  intro x s t hs st tr
  have a := white.annCost env hs st tr K
  have b := black.annCost env hs st tr K
  have bound := mul_le_mul a (pow_le_pow_left₀ measureReal_nonneg b 2)
    (sq_nonneg _) (measureReal_nonneg.trans a)
  refine ((three_cost p x s t).trans bound).trans ?_
  have sp : 0 < (s:ℝ) := by positivity
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ex : ((s:ℝ)/(t:ℝ))^armExponent *
      (((s:ℝ)/(t:ℝ))^armExponent)^2 = ((s:ℝ)/(t:ℝ))^(5/16:ℝ) := by
    rw [sq,← Real.rpow_add (div_pos sp tp),← Real.rpow_add (div_pos sp tp)]
    congr 1
    norm_num [armExponent]
  rw [← ex,tripleCoeff]
  exact le_of_eq (by ring)

end
end KiwiLean.R404.Triangular.Pivotal
