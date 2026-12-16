import KiwiLean.R199.PhaseClusters

/-!
# Counting almost-target words with a light letter

Distinguish a light prime as the last letter and peel off the
other letters in any order. Having fixed these, the last prime
must lie in an arc of reciprocal mass at most η. At each step the
integer range shrinks by the prime just peeled off. This counts
even words with repeated letters and multiple representations.
-/

namespace KiwiLean.R199

open Finset
noncomputable section

def hit (P : Finset ℕ) (N : ℕ) := P.biUnion fun p => multiples (segment N) p

theorem hit_bound (P : Finset ℕ) (N : ℕ) :
    ((hit P N).card : ℝ) ≤ N*mass P := by
  refine (Nat.cast_le.mpr (card_biUnion_le (t := fun p => multiples (segment N) p))).trans ?_
  rw [Nat.cast_sum, mass, mul_sum]
  exact sum_le_sum fun p _ => multiples_bound N p

namespace Dyadic

def loss (f : Phase) (P U : Finset ℕ) (t : ℝ) : ℕ → ℂ → ℕ → Finset ℕ
| 0, u, N => hit (near f U u t) N
| k+1, u, N => hit (near f U u t) N ∪
    P.biUnion fun p => (loss f P U t k (u*f.value p) (N/p)).image (p*·)

private theorem loss_last {f : Phase} {P U : Finset ℕ} {u : ℂ} {t : ℝ} {N n p : ℕ}
    (hn : n ∈ segment N) (hp : p ∈ U) (d : p ∣ n) (good : ‖1 + u*f.value p‖ ≤ t)
    (k : ℕ) : n ∈ loss f P U t k u N := by
  have he : n ∈ hit (near f U u t) N :=
    mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, good⟩, mem_filter.mpr ⟨hn, d⟩⟩
  cases k with
  | zero => exact he
  | succ k => exact mem_union_left _ he

private theorem loss_peel {f : Phase} {P U : Finset ℕ} {u : ℂ} {t : ℝ} {N n p k : ℕ}
    (pr : ∀ q ∈ P, q.Prime) (hn : n ∈ segment N) (hp : p ∈ U)
    (w : List ℕ) (hw : ∀ q ∈ w, q ∈ P) (len : w.length ≤ k)
    (d : p*w.prod ∣ n) (good : ‖1 + u*(f.value p * (w.map f.value).prod)‖ ≤ t) :
    n ∈ loss f P U t k u N := by
  induction w generalizing N n k u with
  | nil =>
    simp only [List.prod_nil, List.map_nil, mul_one] at d good
    exact loss_last hn hp d good k
  | cons q w ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      have hq := hw q List.mem_cons_self
      have pos := (pr q hq).pos
      rw [List.prod_cons, mul_left_comm] at d
      have qn := (dvd_mul_right q _).trans d
      obtain ⟨lo, hi⟩ := mem_Icc.mp hn
      have nn : n/q ∈ segment (N/q) := mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd lo qn) pos, Nat.div_le_div_right hi⟩
      have dvd : p*w.prod ∣ n/q :=
        (Nat.mul_dvd_mul_iff_left pos).mp (by rw [Nat.mul_div_cancel' qn]; exact d)
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨q, hq, mem_image.mpr ⟨n/q, ?_, Nat.mul_div_cancel' qn⟩⟩
      apply ih nn (fun r hr => hw r (List.mem_cons_of_mem _ hr))
        (Nat.le_of_succ_le_succ len) dvd
      rw [List.map_cons, List.prod_cons, mul_left_comm (f.value p), ← mul_assoc] at good
      exact good

theorem loss_covers {f : Phase} {P U : Finset ℕ} {t : ℝ} {N n k : ℕ}
    (pr : ∀ q ∈ P, q.Prime) (hn : n ∈ segment N) (len : (primeWord P n).length ≤ k)
    (good : ‖1 + ((primeWord P n).map f.value).prod‖ ≤ t)
    {p : ℕ} (mem : p ∈ primeWord P n) (hp : p ∈ U) :
    n ∈ loss f P U t k 1 N := by
  have perm := List.perm_cons_erase mem
  apply loss_peel pr hn hp ((primeWord P n).erase p)
  · intro q hq
    exact (mem_primeWord.mp (List.erase_sublist.subset hq)).2
  · rw [List.length_erase_of_mem mem]
    exact (Nat.sub_le _ _).trans len
  · have d := primeWord_dvd P (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
    rw [perm.prod_eq, List.prod_cons] at d
    exact d
  · rw [(perm.map f.value).prod_eq, List.map_cons, List.prod_cons] at good
    rwa [one_mul]

theorem loss_bound {f : Phase} {P U : Finset ℕ} {t η C : ℝ} (light : Light f U t η)
    (ep : 0 < η) (m : mass P ≤ C) (k N : ℕ) {u : ℂ} (unit : ‖u‖ = 1) :
    ((loss f P U t k u N).card : ℝ) ≤ (1+C)^k*η*N := by
  have nn := (mass_nonneg P).trans m
  induction k generalizing N u with
  | zero =>
    rw [loss, pow_zero, one_mul, mul_comm η]
    exact (hit_bound _ _).trans (mul_le_mul_of_nonneg_left (light u unit) (by positivity))
  | succ k ih =>
    let T := fun p => (loss f P U t k (u*f.value p) (N/p)).image (p*·)
    have bound : ((P.biUnion T).card : ℝ) ≤ (1+C)^k*η*N*C := by
      refine (Nat.cast_le.mpr (card_biUnion_le (t := T))).trans ?_
      apply le_trans _ (mul_le_mul_of_nonneg_left m (by positivity))
      rw [Nat.cast_sum, mass, mul_sum]
      apply sum_le_sum
      intro p _
      have h : ‖u * f.value p‖ = 1 := by rw [norm_mul, unit, f.unit, one_mul]
      refine (Nat.cast_le.mpr (card_image_le (f := (p*·)))).trans
        ((ih (N/p) h).trans ?_)
      rw [mul_assoc ((1+C)^k*η), ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
    have le : ((hit (near f U u t) N).card : ℝ) ≤ N*η :=
      (hit_bound _ _).trans (mul_le_mul_of_nonneg_left (light _ unit) (by positivity))
    rw [loss]
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add, pow_succ]
    have big : 1 ≤ (1+C)^k := one_le_pow₀ (le_add_of_nonneg_right nn)
    linarith [mul_le_mul_of_nonneg_right big (show 0 ≤ (N:ℝ)*η by positivity)]

end Dyadic
end
end KiwiLean.R199
