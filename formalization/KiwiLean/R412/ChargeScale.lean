import KiwiLean.R412.JointCharge

/-!
# R412: the last useful scale

The same geometric argument applies to the large-window payments
and to the mass of a ball. A single explicit polynomial controls
the cost of moving up one scale, including the no-ancestor case.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Clock
open Parameters

variable {X I : Type*} {M N m h : ℕ} {C : Clock X I M N m} {t : ℝ}

def scaleCost (M : ℕ) (b : ℝ) : ℝ :=
  radix M * (24000000000000 * (M:ℝ)^3 * b^3)

theorem Input.radix_one (H : C.Input) : 1 ≤ radix M := by
  apply one_le_pow₀
  linarith [H.hb.trans H.hb']

theorem Input.scale_pos (H : C.Input) : 0 < scaleCost M C.b := by
  have hm := H.hm
  have hb := zero_lt_one.trans_le H.hb
  unfold scaleCost radix
  positivity

theorem Input.short_scale (H : C.Input) (hp : C.u h/(8*M) ≤ 3*t) :
    C.s h ≤ 24000000000000 * (M:ℝ)^3 * C.b^3*t := by
  have hm := H.hm
  have hb := zero_lt_one.trans_le H.hb
  rw [u,small_eq hm H.hb,div_div] at hp
  exact ((div_le_iff₀ (by positivity)).mp hp).trans (le_of_eq (by ring))

theorem Input.short_initial (H : C.Input) (ht : 0 ≤ t) (hp : C.u 0/(8*M) ≤ 3*t) :
    C.s 0 ≤ scaleCost M C.b*t := by
  have hb := zero_lt_one.trans_le H.hb
  rw [scaleCost,mul_assoc]
  exact (H.short_scale hp).trans (le_mul_of_one_le_left (by positivity) H.radix_one)

theorem Input.short_previous (H : C.Input) (hh : h < N) (hp : C.u (h+1)/(8*M) ≤ 3*t) :
    C.s h ≤ scaleCost M C.b*t := by
  rw [H.radix_eq h hh,scaleCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (H.short_scale hp) (zero_le_one.trans H.radix_one)

theorem Input.last_scale (H : C.Input) (p : ℕ → Prop) (hh : h ≤ N) (ht : 0 ≤ t)
    (htop : ¬ p h) (hs : ∀ i ≤ h, ¬p i → C.u i/(8*M) ≤ 3*t) :
    C.s 0 ≤ scaleCost M C.b*t ∨
      ∃ j < h, p j ∧ C.s j ≤ scaleCost M C.b*t := by
  by_cases hp : ∃ i ≤ h, p i
  · obtain ⟨i,hi,hp⟩ := hp
    let j := Nat.findGreatest p h
    have hj : p j := Nat.findGreatest_spec hi hp
    have hl : j < h := lt_of_le_of_ne (Nat.findGreatest_le h) (by rintro he; exact htop (he ▸ hj))
    have hn : ¬p (j+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self j) hl
    exact .inr ⟨j,hl,hj,H.short_previous (hl.trans_le hh) (hs _ hl hn)⟩
  · exact .inl (H.short_initial ht (hs 0 (Nat.zero_le _) (fun h => hp ⟨0,Nat.zero_le _,h⟩)))

theorem Input.last_carrier (H : C.Input) (hh : h ≤ N) (ht : 0 ≤ t)
    (hq : C.v h/(8*M) < 3*t) :
    C.s 0 ≤ scaleCost M C.b*t ∨
      ∃ j < h, 3*t ≤ C.u j/(8*M) ∧ C.s j ≤ scaleCost M C.b*t := by
  have hd := div_le_div_of_nonneg_right (H.scales hh).small_profile (by positivity : 0 ≤ 8*(M:ℝ))
  exact H.last_scale (fun i => 3*t ≤ C.u i/(8*M)) hh ht (hd.trans_lt hq).not_ge
    fun _ _ he => (lt_of_not_ge he).le

theorem Input.last_ball (H : C.Input) (ht : 1 ≤ t) (hn : C.s N = 1) :
    C.s 0 ≤ scaleCost M C.b*t ∨
      ∃ j < N, t < C.u j ∧ C.s j ≤ scaleCost M C.b*t := by
  have hh := H.hb.trans H.hb'
  refine H.last_scale (fun i => t < C.u i) le_rfl (zero_le_one.trans ht)
    (((H.scales le_rfl).small_level.trans (hn.le.trans ht)).not_gt) ?_
  intro i hi hp
  exact (div_le_self (H.scales hi).small_pos.le (by linarith : 1 ≤ 8*(M:ℝ))).trans
    ((le_of_not_gt hp).trans (by linarith))

end KiwiLean.R412.Bump.Clock
