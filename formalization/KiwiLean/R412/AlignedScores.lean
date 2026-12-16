import KiwiLean.R412.NetScore
import KiwiLean.R412.AlignedRadial

/-!
# R412: the exact deterministic scores of §6

Both selected nets use their actual retained profiles. The
unnormalized totals add over all levels to the flattened radial
term. Each directional vector controls a score jump from above;
this uses normalized sums, not the number of sites.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet.Aligned
open Threshold Bump Bump.Parameters

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X]
  {N M m : ℕ} {aux : X → Prop} {b : ℝ} {S : Sheet X I B L E N}
  {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  (O : S.Aligned J aux b y C) (e : E) (j : Fin (N+1)) (a : Bool)

abbrev net := (O.lane j e a).net S.labels S.K

def pairScore (x : X) := (O.net e j false).total x + (O.net e j true).total x

def pulse (x : X) := ∑ h, O.pairScore e h x

def score (T : ℝ) (x : X) := T * S.radial e x + O.pulse e x

variable {x z : X} {r T : ℝ}

private theorem pair_abs (a b c d : ℝ) :
    |a+b-(c+d)| ≤ |a-c| + |b-d| := by
  rw [add_sub_add_comm]
  exact abs_add_le _ _

theorem pair_bound (h : pdist (O.metric j e) x z ≤ r) :
    |O.pairScore e j x - O.pairScore e j z| ≤ r*(S.ruler e).norm + r*(S.ruler e).norm := by
  have he (a : Bool) : |(O.net e j a).total x - (O.net e j a).total z| ≤ r*(S.ruler e).norm :=
    ((O.net e j a).total_le (O.direct j e a x z)).trans
      (mul_le_mul_of_nonneg_right h (zero_le_one.trans (S.ruler e).norm_ge))
  exact (pair_abs ..).trans (add_le_add (he false) (he true))

theorem score_bound (hr : 0 ≤ r) (ht : 2*(N+1:ℝ)*(S.ruler e).norm ≤ T)
    (h : ∀ a, pdist (O.vector a e) x z ≤ r) : |O.score e T x-O.score e T z| ≤ 2*T*r := by
  have hp : |O.pulse e x-O.pulse e z| ≤ T*r := by
    rw [pulse,pulse,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum fun i _ => O.pair_bound e i (h (some i))).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    exact (le_of_eq (show _ = 2*(N+1:ℝ)*(S.ruler e).norm*r by ring)).trans
      (mul_le_mul_of_nonneg_right ht hr)
  have ht' : 0 ≤ T := by
    have := (S.ruler e).norm_ge
    apply le_trans _ ht
    positivity
  have hu : |T*S.radial e x-T*S.radial e z| ≤ T*r := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ht']
    exact mul_le_mul_of_nonneg_left (h none) ht'
  exact ((pair_abs ..).trans (add_le_add hu hp)).trans_eq (by ring)

theorem score_tied (H : S.Flats) (ht : 2*(N+1:ℝ)*(S.ruler e).norm ≤ T)
    (h : (S.ruler e).tied x z) : O.score e T x = O.score e T z := by
  have he := O.score_bound e le_rfl ht (fun a => (O.vector_tied H a e x z h).le)
  rw [mul_zero] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

end KiwiLean.R412.Adaptive.Sheet.Aligned
