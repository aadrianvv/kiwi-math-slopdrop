import KiwiLean.R404.TriangularClockMandatory
import KiwiLean.R404.TriangularClockInduction

/-!
# A signed comparison from one-color bottleneck counts

The sum is unconditioned, i.e. already multiplied by the probability
of the arm event. At reflected parameter it counts indispensable black
sites in the same model. Only their difference, not either absolute
count, has to be controlled. No near-critical comparison is assumed.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm Pivotal MeasureTheory Set Real Filter
open scoped Classical
noncomputable section

def mandatoryMass (p : Icc (0:ℝ) 1) (k : ℕ) : ℝ :=
  letI : Fintype (boxAround 0 k) := (finite_boxAround 0 k).fintype
  ∑ x : boxAround 0 k, (siteLaw p).real (mandatory x k)

theorem mandatory_nonneg (p : Icc (0:ℝ) 1) (k : ℕ) : 0 ≤ mandatoryMass p k :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

theorem directed_eq_imbalance {p : Icc (0:ℝ) 1} (hp : (p:ℝ) ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    directedMass p k = mandatoryMass p k / (p:ℝ) -
      mandatoryMass (unitInterval.symm p) k / (1-(p:ℝ)) := by
  unfold mandatoryMass directedMass
  rw [Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mandatory_factor,mandatory_factor,directed_reflect]
  change _ = _ * (p:ℝ) / (p:ℝ) - _ * (1-(p:ℝ)) / (1-(p:ℝ))
  rw [mul_div_cancel_right₀ _ hp.1.ne',mul_div_cancel_right₀ _ (sub_pos.mpr hp.2).ne']

theorem critical_stationary (k : ℕ) : deriv (profile k) (critical:ℝ) = 0 := by
  have hc : unitInterval.symm critical = critical := by
    apply Subtype.ext
    norm_num [critical,unitInterval.symm]
  rw [(profile_russo critical k).deriv,directed_eq_imbalance (by norm_num [critical]),hc]
  norm_num [critical]

/-- Difference of the two expected counts on the arm event.
The inductive upper bound may be used up through the current radius.
No assumption is made at parameters below 1/2. -/
def ImbalanceCost : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
    ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ Ioo (1/2:ℝ) (3/4) →
      ((q:ℝ)-1/2)*(k:ℝ)^(3/4:ℝ) < 1/4 → Below K q (k+1) →
      mandatoryMass q k - mandatoryMass (unitInterval.symm q) k ≤
        A * (k:ℝ)^(3/4:ℝ) * boxMass q k

theorem ImbalanceCost.signed (H : ImbalanceCost) : SignedCost := by
  intro K hK
  obtain ⟨A,hA,h⟩ := H K hK
  have ap : 0 < A := zero_lt_one.trans_le hA
  have kp' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨2*A*K,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hA) hK,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with k cost hk
  intro p hp small below band
  have kp : 0 < (k:ℝ) := by positivity
  have pp : (p:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith only [hp.1,hp.2]
  have atMost : Below K p (k+1) := by
    intro n hn nk
    rcases (Nat.le_of_lt_succ nk).eq_or_lt with rfl|lt
    · exact band.2.le
    exact below n hn lt
  have cross := cost p hp small atMost
  have c := mandatory_nonneg (unitInterval.symm p) k
  have deriv_bound :
      directedMass p k ≤ (mandatoryMass p k - mandatoryMass (unitInterval.symm p) k) / (p:ℝ) := by
    rw [directed_eq_imbalance pp,sub_div]
    exact sub_le_sub_left (div_le_div_of_nonneg_left c
      (sub_pos.mpr pp.2) (by linarith only [hp.1])) _
  refine deriv_bound.trans ((div_le_iff₀ pp.1).mpr (cross.trans ?_))
  have id : (k:ℝ)^(3/4:ℝ)*(k:ℝ)^(-(5/4:ℝ)) = (k:ℝ)^(-(1/2:ℝ)) := by
    rw [← Real.rpow_add kp]
    norm_num
  calc
    _ ≤ A*(k:ℝ)^(3/4:ℝ) * (K * (k:ℝ)^(-(5/4:ℝ))) :=
      mul_le_mul_of_nonneg_left band.2.le (by positivity)
    _ = 2*A*K*(k:ℝ)^(-(1/2:ℝ)) * (1/2) := by rw [← id]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp.1.le (by positivity)

#print axioms directed_eq_imbalance
#print axioms critical_stationary
#print axioms ImbalanceCost.signed

end
end KiwiLean.R404.Triangular.Clock
