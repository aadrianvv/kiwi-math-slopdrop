import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

namespace KiwiLean.P3a
open PowerSeries
open scoped BigOperators Classical
set_option maxHeartbeats 900000

noncomputable def digitSection {R : Type*} [Semiring R] (β j : ℕ)
    (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => PowerSeries.coeff (β*n+j) F)

@[simp] theorem coeff_digitSection {R : Type*} [Semiring R] (β j : ℕ)
    (F : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (digitSection β j F) = PowerSeries.coeff (β*n+j) F := by
  simp [digitSection]

/-- Digit extraction commutes with the undilated factor after a Mahler step. -/
theorem digitSection_mul_expand {R : Type*} [CommRing R] (β : ℕ)
    (hβ : β≠0) (j : ℕ) (hj : j<β) (F G : PowerSeries R) :
    digitSection β j (F * PowerSeries.expand β hβ G) = digitSection β j F * G := by
  classical
  ext n
  let m := β*n+j
  rw [coeff_digitSection,mul_comm F _,mul_comm (digitSection β j F) G,
    PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  change (∑ p ∈ Finset.antidiagonal m, PowerSeries.coeff p.1 (PowerSeries.expand β hβ G) *
    PowerSeries.coeff p.2 F) =
    ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 G *
    PowerSeries.coeff p.2 (digitSection β j F)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let S := (Finset.range (n+1)).image (β * ·)
  have he (k : ℕ) (hk : k≤n) : β*k≤m := (Nat.mul_le_mul_left β hk).trans (Nat.le_add_right _ _)
  have hS : S ⊆ Finset.range (m+1) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (he k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  have hzero (x : ℕ) (hx : x∈Finset.range (m+1)) (hno : x∉S) :
      PowerSeries.coeff x (PowerSeries.expand β hβ G)*PowerSeries.coeff (m-x) F=0 := by
    have H : ¬β∣x := by
      rintro ⟨k,rfl⟩
      have hh : β*k≤m := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      have hk : k≤n := by
        by_contra! h
        have h' := Nat.mul_le_mul_left β h
        dsimp only [m] at hh
        rw [Nat.mul_succ] at h'
        omega
      exact hno (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩)
    rw [PowerSeries.coeff_expand_of_not_dvd β hβ G H,zero_mul]
  rw [←Finset.sum_subset hS hzero]
  unfold S
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hβ) h)]
  apply Finset.sum_congr rfl
  intro k hk
  have hh : k≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_expand_mul,coeff_digitSection]
  apply congrArg (fun x => PowerSeries.coeff k G * PowerSeries.coeff x F)
  change β*n+j-β*k=β*(n-k)+j
  rw [Nat.mul_sub_left_distrib]
  have hb : β*k ≤ β*n := Nat.mul_le_mul_left β hh
  omega

#print axioms digitSection_mul_expand
end KiwiLean.P3a
