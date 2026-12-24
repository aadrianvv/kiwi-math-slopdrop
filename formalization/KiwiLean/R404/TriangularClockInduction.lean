import KiwiLean.R404.TriangularClockInfluence
import KiwiLean.R404.TriangularClockBarrier
import KiwiLean.R404.TriangularClockEnvelope

/-!
# An inductive signed-cost criterion for the four-arm comparison

The input concerns only the upward signed derivative, on the positive
half of the parameter window and during a possible first doubling.
At that parameter any strictly smaller integer radius can already use
the desired upper bound. Constants may depend on the inductive bound;
the width of the window is chosen last.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

/-- Only smaller radii at this same parameter. -/
def Below (K : ℝ) (p : Icc (0:ℝ) 1) (k : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < k → boxMass p n ≤ K * (n:ℝ)^(-(5/4:ℝ))

/-- The window, the lower half of the profile, configurations with
large smaller-scale costs, and negative growth are not assumed controlled. -/
def SignedCost : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ k : ℕ in atTop,
    ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ Ioo (1/2:ℝ) (3/4) →
      ((q:ℝ)-1/2)*(k:ℝ)^(3/4:ℝ) < 1/4 → Below K q k →
      boxMass q k ∈ Ioo (K/2 * (k:ℝ)^(-(5/4:ℝ))) (K * (k:ℝ)^(-(5/4:ℝ))) →
      directedMass q k ≤ L * (k:ℝ)^(-(1/2:ℝ))

variable {T : ℝ → Set Site} {C d b A K L : ℝ}

private theorem finite_radius (Kp : 0 < K)
    (base : ∀ k : ℕ, 1 ≤ k → 2*boxMass critical k ≤ K * (k:ℝ)^(-(5/4:ℝ))) (N : ℕ) :
    ∃ η > 0, ∀ u : ℝ, |u-1/2| < η → ∀ k : ℕ, 1 ≤ k → k < N →
      profile k u < K * (k:ℝ)^(-(5/4:ℝ)) := by
  have H : ∀ᶠ u in 𝓝 (1/2:ℝ), ∀ k ∈ Ico 1 N,
      profile k u < K * (k:ℝ)^(-(5/4:ℝ)) := by
    refine (Set.finite_Ico 1 N).eventually_all.mpr ?_
    intro k hk
    have pos : 0 < K*(k:ℝ)^(-(5/4:ℝ)) := by
      have := hk.1
      positivity
    have h : profile k (1/2) < K*(k:ℝ)^(-(5/4:ℝ)) := by
      change profile k critical < _
      rw [profile_eq]
      linarith only [base k hk.1,pos]
    exact (profile_diff k).continuous.continuousAt.eventually (gt_mem_nhds h)
  obtain ⟨η,hη,Hη⟩ := Metric.eventually_nhds_iff.mp H
  exact ⟨η,hη,fun u hu k hk kn => Hη (by rwa [Real.dist_eq]) k ⟨hk,kn⟩⟩

private theorem scale_budget {k : ℕ} (kp : 0 < (k:ℝ)) (kp' : 0 < K) (lp : 0 < L)
    {u : ℝ} (small : (u-1/2)*(k:ℝ)^(3/4:ℝ) ≤ K/(4*L)) :
    (u-1/2)*(L*(k:ℝ)^(-(1/2:ℝ))) < K/2*(k:ℝ)^(-(5/4:ℝ)) := by
  have sum : (k:ℝ)^(3/4:ℝ)*(k:ℝ)^(-(5/4:ℝ)) = (k:ℝ)^(-(1/2:ℝ)) := by
    rw [← Real.rpow_add kp]
    norm_num
  have ub : ((u-1/2)*(k:ℝ)^(3/4:ℝ))*L < K/2 := by
    linarith only [kp',(le_div_iff₀ (by positivity)).mp small]
  rw [← sum]
  exact (by ring : (u-1/2)*(L*((k:ℝ)^(3/4:ℝ)*(k:ℝ)^(-(5/4:ℝ)))) =
      ((u-1/2)*(k:ℝ)^(3/4:ℝ)*L)*(k:ℝ)^(-(5/4:ℝ))).trans_lt
    (mul_lt_mul_of_pos_right ub (by positivity))

theorem SignedCost.window (H : SignedCost) (disk : DiskInput T C d)
    (order : CriticalOrder b A) : ∃ E > 0, ∃ K ≥ 1, Window E K := by
  obtain ⟨K,hK,base⟩ := order.uniform disk
  obtain ⟨L,hL,large⟩ := H K hK
  obtain ⟨N,hn⟩ := eventually_atTop.1 large
  have kp' : 0 < K := zero_lt_one.trans_le hK
  have lp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨η,hη,finite⟩ := finite_radius kp' base N
  let E := min (1/4:ℝ) (min (η/2) (K/(4*L)))
  have ep : 0 < E := by unfold E; positivity
  have small : E ≤ 1/4 := min_le_left _ _
  have close : E < η := (min_le_of_right_le (min_le_left _ _)).trans_lt (half_lt_self hη)
  have pay : E ≤ K/(4*L) := min_le_of_right_le (min_le_right _ _)
  have step (k : ℕ) (hk : 1 ≤ k) (p : Icc (0:ℝ) 1) (cp : 1/2 ≤ (p:ℝ))
      (time : ((p:ℝ)-1/2)*(k:ℝ)^(3/4:ℝ) ≤ E) :
      boxMass p k ≤ K * (k:ℝ)^(-(5/4:ℝ)) := by
    induction k using Nat.strong_induction_on generalizing p with
    | h k ih =>
      have kp : 0 < (k:ℝ) := by positivity
      have t : (p:ℝ)-1/2 ≤ E :=
        (le_mul_of_one_le_right (sub_nonneg.mpr cp)
          (Real.one_le_rpow (by exact_mod_cast hk) (by norm_num))).trans time
      rw [← profile_eq]
      rcases lt_or_ge k N with lt|ge
      · exact (finite p (by rw [abs_of_nonneg (sub_nonneg.mpr cp)]; exact t.trans_lt close)
          k hk lt).le
      have initial : profile k (1/2) ≤ K/2*(k:ℝ)^(-(5/4:ℝ)) := by
        change profile k critical ≤ _
        rw [profile_eq]
        linarith only [base k hk]
      have twice : 2*(K/2*(k:ℝ)^(-(5/4:ℝ))) = K*(k:ℝ)^(-(5/4:ℝ)) := by ring
      rw [← twice]
      refine le_of_lt (doubling_barrier (profile_diff k) initial (by positivity) cp
        (by positivity) (scale_budget kp kp' lp (time.trans pay)) ?_)
      intro u hu band
      rw [twice] at band
      have uu : u < 3/4 := by linarith only [hu.2,t,small]
      let q : Icc (0:ℝ) 1 := ⟨u,by constructor <;> linarith only [hu.1,uu]⟩
      have dose : (u-1/2)*(k:ℝ)^(3/4:ℝ) < E :=
        (mul_lt_mul_of_pos_right (sub_lt_sub_right hu.2 _) (by positivity)).trans_le time
      have below : Below K q k := by
        intro n hn' nk
        refine ih n nk hn' q hu.1.le ?_
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n)
          (by exact_mod_cast nk.le) (by norm_num)) (sub_nonneg.mpr hu.1.le)).trans dose.le
      change deriv (profile k) (q:ℝ) ≤ _
      rw [(profile_russo q k).deriv]
      apply hn k ge q ⟨hu.1,uu⟩ (dose.trans_le small) below
      rwa [← profile_eq]
  refine ⟨E,ep,K,hK,?_⟩
  intro k hk p time
  change |(p:ℝ)-1/2| * (k:ℝ)^(3/4:ℝ) ≤ E at time
  rcases le_total (1/2:ℝ) p with cp|pc
  · rw [abs_of_nonneg (sub_nonneg.mpr cp)] at time
    exact step k hk p cp time
  rw [← box_reflect]
  refine step k hk _ (show (1:ℝ)/2 ≤ 1-(p:ℝ) by linarith only [pc]) ?_
  change (1-(p:ℝ)-1/2)*(k:ℝ)^(3/4:ℝ) ≤ E
  rwa [show 1-(p:ℝ)-1/2 = |(p:ℝ)-1/2| by rw [abs_of_nonpos (sub_nonpos.mpr pc)]; ring]

/-- Recover exactly the original probability-scaled comparison. -/
theorem SignedCost.stability (H : SignedCost) (disk : DiskInput T C d)
    (order : CriticalOrder b A) : ∃ δ B : ℝ, Stability δ B := by
  obtain ⟨E,he,M,hM,power⟩ := H.window disk order
  obtain ⟨c,hc,low⟩ := disk.lower_box
  have mp : 0 < M := zero_lt_one.trans_le hM
  refine ⟨E*c,M/c,⟨by positivity,by positivity,?_⟩⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),low] with k hk h
  intro p dose
  have kp : 0 < (k:ℝ) := by positivity
  have split : (k:ℝ)^(3/4:ℝ)*(k:ℝ)^(5/4:ℝ) = (k:ℝ)^2 := by
    rw [← Real.rpow_add kp,show (3:ℝ)/4+5/4=2 by norm_num]
    norm_num
  have time : |(p:ℝ)-(critical:ℝ)| *(k:ℝ)^(3/4:ℝ) ≤ E := by
    apply le_of_mul_le_mul_right _ hc
    refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
    rw [← split] at dose
    convert dose using 1
    ring
  refine (power k hk p time).trans ?_
  rw [Real.rpow_neg kp.le,← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos kp _),mul_assoc]
  exact ((div_mul_cancel₀ _ hc.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left h (by positivity)))

#print axioms SignedCost.window
#print axioms SignedCost.stability

end
end KiwiLean.R404.Triangular.Clock
