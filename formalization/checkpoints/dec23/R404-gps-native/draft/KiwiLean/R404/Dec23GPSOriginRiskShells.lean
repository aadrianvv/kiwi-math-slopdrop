import KiwiLean.R404.Dec23GPSDyadicWeights
import KiwiLean.R404.Dec23GPSDyadicCount
import KiwiLean.R404.Dec23GPSCenteredRiskCore
import KiwiLean.R404.Dec23GPSFiniteRecurrence

/-! The other half of the discrete GPS perturbation estimate (8.5).
Only sites inside the *smaller*, initially failed importance box are
charged; their spatial cost is O(q k^(3/4) t^(-5/4)), rather than just
O(t^(-5/4)). The small inner-scale factor is what is needed for removal
of the marked-process cutoff. -/
noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

theorem frozen_center (x : Site) (t : ℕ) (u : Config) :
    wildcard x 0 t u (fun _=>false) ↔ physicalArms x t u := by
  rw [wildcard_center]
  constructor
  · rintro ⟨v,allow,hit⟩
    exact (physical_congr (fun z hz => by
      by_contra ne;exact Bool.noConfusion (allow z (fun e => hz.2 (mem_singleton_iff.mpr e)) ne))).mp hit
  · exact fun h => ⟨u,fun _ _ bad => (bad rfl).elim,h⟩

theorem fee_mono_center (p q : Bias) (j : Site) (n t : ℕ) :
    shellFee p q j (2^n) 0 t≤shellFee p q j (2^n) 1 t := by
  unfold shellFee
  split_ifs with h
  · have H : ((siteLaw p).prod (siteLaw q)).real (armZone 0 0 (2^n/8))≤
        ((siteLaw p).prod (siteLaw q)).real (armZone 0 1 (2^n/8)) :=
      measureReal_mono (fun _ => wildcard_crop (by decide : 0≤1) (by omega) le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H q.property.1) measureReal_nonneg) measureReal_nonneg
  · exact le_rfl

theorem raw_origin_dyadic (a A : ℝ) (ap : 1≤a) (a4 : a<4) (q : Bias)
    (j K k : ℕ) (kp : 1≤k) (places : k<2^(K+1)) (kt : 4*k<2^j) (kj : K≤j)
    (bound : ∀u≤j, ∀v,normalized a half q v u≤2*A) :
    GPSPlane.originRisk k (2^j) q ≤
      25*a^8*q.val*(1/a^j)*(2*A)^3*((4/a)^(K+1)/(4/a-1)) := by
  let β:=4/a
  have a0 : 0<a := zero_lt_one.trans_le ap
  have b1 : 1<β := (one_lt_div a0).mpr a4
  have ac : 0≤2*A := (zero_le_one.trans (le_max_left _ _ : 1≤normalized a half q 0 j)).trans (bound j le_rfl 0)
  let μ:=(siteLaw half).prod (siteLaw q)
  have ident : GPSPlane.angularRisk 0 (2^j) (importantSites k) =
      {b:Config×Config|wildcard 0 0 (2^j) b.1 b.2 ∧ ¬wildcard 0 0 k b.1 (fun _=>false)} := by
    ext b;rw [mem_ofPred_eq,wildcard_center,frozen_center]
    exact and_comm
  have origin := finite_three_zone_recurrence (s:=0) (S:=0) (T:=k) (t:=2^j) (by decide) kp kt
    (fun z=>2^idx z) idx_control half q
  change μ.real (GPSPlane.angularRisk 0 (2^j) (importantSites k))≤_
  rw [ident]
  apply origin.trans
  have fee (z : middleSites 0 k) := (fee_mono_center half q z.val (idx z) (2^j)).trans (fee_weight half q a ap 0 j (idx z) z.val)
  refine (Finset.sum_le_sum (fun z _=>fee z)).trans ((dyadic_sum _ _ (K+1) places _ (innerWeight_pos a0 half q 0 j)).trans ?_)
  have g0 (v u : ℕ) : 0≤normalized a half q v u := zero_le_one.trans (le_max_left _ _)
  let cap:=25*a^8*q.val*(1/a^j)
  have cp : 0≤cap := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg a0.le _)) q.property.1) (by positivity)
  have point (n : ℕ) (hn : n∈range (K+1)) : 25*4^n*innerWeight a half q 0 j n≤cap*(2*A)^3*β^n := by
    have ns : n-3≤j := by have := mem_range.mp hn;omega
    have h1:=bound (n-3) ns 0;have h2:=bound j le_rfl (n+2)
    rw [counted_weight,pow_zero]
    change cap*(β^n*normalized a half q 0 (n-3)*normalized a half q 0 (n-3)*normalized a half q (n+2) j)≤_
    calc
      _ ≤ cap*(β^n*(2*A)*(2*A)*(2*A)) := by
        gcongr <;> first | exact h1 | exact h2 | exact cp | exact g0 _ _ | positivity
      _ = _ := by ring
  refine (Finset.sum_le_sum point).trans ?_
  rw [←Finset.mul_sum]
  have sum : ∑n∈range (K+1),β^n≤β^(K+1)/(β-1) := by
    rw [le_div_iff₀ (sub_pos.mpr b1),geom_sum_mul];linarith
  exact mul_le_mul_of_nonneg_left sum (mul_nonneg cp (pow_nonneg ac _))
#print axioms raw_origin_dyadic
end KiwiLean.R404.Triangular.GPSLocal
