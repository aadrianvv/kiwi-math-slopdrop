import KiwiLean.R199.PrimeWords
import KiwiLean.R199.ActiveMass

/-!
# Products of unit labels and the inactive-prime error
-/

namespace KiwiLean.R199

open Finset Filter Real
noncomputable section

namespace Phase

theorem one (f : Phase) : f.value 1 = 1 := by
  have nz : f.value 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [f.unit]; norm_num)
  apply mul_left_cancel₀ nz
  rw [← f.mul _ _ one_ne_zero one_ne_zero, one_mul, mul_one]

theorem factors (f : Phase) {n : ℕ} (hn : n ≠ 0) :
    f.value n = (n.primeFactorsList.map f.value).prod := by
  have aux (w : List ℕ) (nz : w.prod ≠ 0) :
      f.value w.prod = (w.map f.value).prod := by
    induction w with
    | nil => exact f.one
    | cons p w ih =>
      rw [List.prod_cons] at nz
      rw [List.prod_cons, f.mul _ _ (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
        ih (right_ne_zero_of_mul nz), List.map_cons, List.prod_cons]
  simpa only [Nat.prod_primeFactorsList hn] using
    aux n.primeFactorsList (by rwa [Nat.prod_primeFactorsList hn])

theorem unit_prod (f : ℕ → ℂ) (unit : ∀ p, ‖f p‖ = 1) (w : List ℕ) :
    ‖(w.map f).prod‖ = 1 := by
  induction w with
  | nil => exact norm_one
  | cons p w ih => rw [List.map_cons, List.prod_cons, norm_mul, unit, ih, one_mul]

def extend (P : Finset ℕ) (g : ℕ → ℂ) (unit : ∀ p, ‖g p‖ = 1) : Phase where
  value n := ((primeWord P n).map g).prod
  unit n := unit_prod g unit _
  mul m n hm hn := by
    rw [((primeWord_mul P hm hn).map g).prod_eq, List.map_append, List.prod_append]

theorem extend_prime {P : Finset ℕ} {g : ℕ → ℂ} {unit : ∀ p, ‖g p‖ = 1}
    {p : ℕ} (hp : p.Prime) :
    (extend P g unit).value p = if p ∈ P then g p else 1 := by
  by_cases mem : p ∈ P <;> simp [extend, primeWord, Nat.primeFactorsList_prime hp, mem]

theorem extend_root {P : Finset ℕ} {g : ℕ → ℂ} {unit : ∀ p, ‖g p‖ = 1}
    {q : ℕ} (root : ∀ p, g p ^ q = 1) (n : ℕ) :
    (extend P g unit).value n ^ q = 1 := by
  change (powMonoidHom q) ((primeWord P n).map g).prod = 1
  rw [← List.prod_map_hom]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact root p

theorem product_error {f g : ℕ → ℂ} (uf : ∀ p, ‖f p‖ = 1) (ug : ∀ p, ‖g p‖ = 1)
    {t : ℝ} (w : List ℕ) (h : ∀ p ∈ w, ‖f p - g p‖ ≤ t) :
    ‖(w.map f).prod - (w.map g).prod‖ ≤ w.length*t := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.length_cons,
      Nat.cast_succ, add_mul, one_mul]
    have close := h p List.mem_cons_self
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have step := norm_add_le (f p*((w.map f).prod - (w.map g).prod))
      ((f p - g p)*(w.map g).prod)
    rw [norm_mul, uf, one_mul, norm_mul, unit_prod _ ug, mul_one] at step
    refine le_trans (le_of_eq ?_) (step.trans (add_le_add tail close))
    congr 1
    ring

theorem near_transfer {x y : ℂ} {t s : ℝ} (near : ‖1+x‖ ≤ t) (close : ‖x-y‖ ≤ s) :
    ‖1+y‖ ≤ t+s := by
  have he : 1+y = (1+x) - (x-y) := by abel
  rw [he]
  exact norm_sub_le_of_le near close

private theorem length_bound {n N : ℕ} (mem : n ∈ segment N) :
    (n.primeFactorsList.length:ℝ) ≤ 2*log N := by
  obtain ⟨pos, le⟩ := mem_Icc.mp mem
  have low (w : List ℕ) (pr : ∀ p ∈ w, p.Prime) : 2^w.length ≤ w.prod := by
    induction w with
    | nil => simp
    | cons p w ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (pr p List.mem_cons_self).two_le
        (ih fun q hq => pr q (List.mem_cons_of_mem _ hq))
  have small := low n.primeFactorsList fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  rw [Nat.prod_primeFactorsList (Nat.one_le_iff_ne_zero.mp pos)] at small
  have bound : (2:ℝ)^n.primeFactorsList.length ≤ N := by exact_mod_cast small.trans le
  have lg := log_le_log (by positivity) bound
  rw [log_pow] at lg
  nlinarith [log_two_gt_d9, show (0:ℝ) ≤ n.primeFactorsList.length by positivity]

private theorem inactive_error (f : Phase) {N n : ℕ} (mem : n ∈ segment N) :
    ‖f.value n - ((primeWord (activePrimes f N) n).map f.value).prod‖ ≤
      2*log N*(1/(log N)^4) := by
  let P := activePrimes f N
  let g := fun p => if p ∈ P then f.value p else 1
  have unit (p : ℕ) : ‖g p‖ = 1 := by
    unfold g
    split
    · exact f.unit p
    · exact norm_one
  have same (w : List ℕ) : ((w.filter fun p => p ∈ P).map f.value).prod = (w.map g).prod := by
    induction w with
    | nil => rfl
    | cons p w ih => by_cases hp : p ∈ P <;> simp [g, hp, ih]
  have pos := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp mem).1
  rw [f.factors pos, primeWord, same]
  apply le_trans _ (mul_le_mul_of_nonneg_right (length_bound mem) (by positivity))
  apply product_error f.unit unit
  intro p hp
  obtain ⟨prime, dvd⟩ := (Nat.mem_primeFactorsList pos).mp hp
  have inN : p ∈ Nat.primesLE N :=
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero pos) dvd).trans
      (mem_Icc.mp mem).2, prime⟩
  unfold g
  split
  · rw [sub_self, norm_zero]
    positivity
  · rename_i h
    exact le_of_not_gt fun off => h (mem_filter.mpr ⟨inN, off⟩)

theorem eventually_active {t : ℝ} (tp : 0 < t) :
    ∀ᶠ N : ℕ in atTop, ∀ (f : Phase) (n : ℕ), n ∈ segment N →
      ‖1+f.value n‖ ≤ 1/(log N)^6 →
      ‖1 + ((primeWord (activePrimes f N) n).map f.value).prod‖ ≤ t := by
  have grow : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop (3/t))] with N one big
  intro f n mem close
  refine (near_transfer close (inactive_error f mem)).trans ?_
  have pos := zero_lt_one.trans_le one
  have six : log N ≤ log N ^ 6 := le_self_pow₀ one (by decide)
  have four : (log N)^2 ≤ log N ^ 4 := pow_le_pow_right₀ one (by decide)
  have h₁ := one_div_le_one_div_of_le pos six
  have h₂ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) four)
    (show 0 ≤ 2*log N by positivity)
  have he : 1/log N + 2*log N*(1/(log N)^2) = 3/log N := by field_simp; ring
  exact (add_le_add h₁ h₂).trans (he.le.trans
    ((div_le_iff₀ pos).mpr (by linarith [(div_le_iff₀ tp).mp big])))

end Phase
end
end KiwiLean.R199
