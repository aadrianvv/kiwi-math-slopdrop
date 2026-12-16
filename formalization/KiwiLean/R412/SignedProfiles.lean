import KiwiLean.R412.RetainedLoad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R412: the signed profiles in the fine and coarse nets

Use the specified threshold and central interval. After deletion at
most two hundredths of the net scale have been lost. The estimates
apply to the full central transition, to either half of it and to a
comparison transferred from a nearby anchor.
-/

set_option autoImplicit false
open Finset

namespace KiwiLean.R412.Threshold.Marking

variable {I α : Type*} [LinearOrder α] [Field α] [IsStrictOrderedRing α]

def beta (D : Marking I α) (s ε K : α) : α → α :=
  D.profile (-ε/10) (ε/10) (100*K/ε) s

structure Budget (D : Marking I α) (M : α) : Prop where
  nonneg : ∀ i ∈ D.labels, 0 ≤ D.mass i
  ordered : ∀ i ∈ D.labels, D.lo i ≤ D.hi i
  total : ∑ i ∈ D.labels, D.mass i * (D.hi i - D.lo i) ≤ M

variable {D : Marking I α} {s ε K x y : α}

theorem beta_mono (D : Marking I α) (hs : 0 ≤ s) (he : 0 < ε) (K : α) :
    Monotone (D.beta s ε K) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left ((D.mesh (show -ε/10 ≤ ε/10 by linarith)).increasing hxy) hs

theorem beta_range (D : Marking I α) (hs : 0 ≤ s) (he : 0 < ε) (K x : α) :
    0 ≤ D.beta s ε K x ∧ D.beta s ε K x ≤ s * ε / 5 := by
  obtain ⟨hl,hu⟩ := (D.mesh (show -ε/10 ≤ ε/10 by linarith)).range
    (B := 100*K/ε) (load := D.load) x
  exact ⟨mul_nonneg hs hl,(mul_le_mul_of_nonneg_left hu hs).trans (by apply le_of_eq; ring)⟩

theorem beta_jump_bound (D : Marking I α) (hs : 0 ≤ s) (he : 0 < ε) (K x y : α) :
    |D.beta s ε K x - D.beta s ε K y| ≤ s * |x-y| := by
  unfold beta profile trim
  rw [← mul_sub,abs_mul,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left ((D.mesh (show -ε/10 ≤ ε/10 by linarith)).lipschitz x y) hs

theorem Budget.transition (h : D.Budget (2*K)) (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 < K)
    (x y : α) :
    s * (slice (-ε/10) (ε/10) y - slice (-ε/10) (ε/10) x - ε/50) ≤
      D.beta s ε K y - D.beta s ε K x := by
  have hb : 0 < 100*K/ε := by positivity
  have ht := (D.deletion (show -ε/10 ≤ ε/10 by linarith) hb.le h.nonneg h.ordered x y).trans h.total
  have hc : 2*K = 100*K/ε * (ε/50) := by field_simp; ring
  rw [hc] at ht
  have hw := le_of_mul_le_mul_left ht hb
  unfold beta profile
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) hs

theorem Budget.half_jump (h : D.Budget (2*K)) (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 < K)
    (hx : x ≤ 0) (hy : 0 ≤ y) (hd : ε/5 ≤ y-x) :
    2*s*ε/25 ≤ D.beta s ε K y - D.beta s ε K x := by
  have hxy : ε/10 ≤ slice (-ε/10) (ε/10) y - slice (-ε/10) (ε/10) x := by
    unfold slice
    simp only [min_eq_right (show -ε/10 ≤ y by linarith),min_eq_left (show x ≤ ε/10 by linarith)]
    rcases le_total (ε/10) y with ha|ha <;> rcases le_total x (-ε/10) with hb|hb <;>
      rw [show min y (ε/10) = _ from (by first | exact min_eq_right ha | exact min_eq_left ha),
        show min x (-ε/10) = _ from (by first | exact min_eq_right hb | exact min_eq_left hb)] <;>
      linarith
  apply le_trans _ (h.transition hs he hk x y)
  rw [show 2*s*ε/25 = s*(ε/10-ε/50) by ring]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) hs

theorem Budget.full_jump (h : D.Budget (2*K)) (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 < K)
    (hx : x ≤ -ε/10) (hy : ε/10 ≤ y) :
    9*s*ε/50 ≤ D.beta s ε K y - D.beta s ε K x := by
  apply le_trans _ (h.transition hs he hk x y)
  have he' : -ε/10 ≤ ε/10 := by linarith
  simp only [slice,min_eq_left hx,min_eq_left (hx.trans he'),min_eq_right hy,
    min_eq_right (he'.trans hy)]
  exact le_of_eq (by ring)

theorem Budget.coarse_transfer {lam : α} (h : D.Budget (2*K)) (hs : 0 ≤ s) (he : 0 < lam)
    (hk : 0 < K) {z : α} (hxy : x ≤ 0) (hy : 0 ≤ y) (hd : 200*lam ≤ y-x)
    (hz : |x-z| ≤ 2*lam) :
    78*s*lam ≤ D.beta s (1000*lam) K y - D.beta s (1000*lam) K z := by
  have he' : 0 < 1000*lam := by positivity
  have hl := h.half_jump hs he' hk hxy hy (by linarith)
  have hu := (D.beta_jump_bound hs he' K x z).trans (mul_le_mul_of_nonneg_left hz hs)
  linarith [(abs_le.mp hu).1]

end KiwiLean.R412.Threshold.Marking
