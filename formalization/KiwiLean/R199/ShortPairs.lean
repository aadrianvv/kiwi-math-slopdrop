import KiwiLean.R199.CrossingTriples
import KiwiLean.R199.CrossingTransport

/-!
# The short interval after the first crossing

For t ≤ 2a two primes above y^a cannot occur together. Pairs with one prime
in (y^(1-a),y^a] and one above y^a force the latter below y^(t-1+a).
-/

namespace KiwiLean.R199.Crossing

open Finset Real Upper Mertens
noncomputable section

def front (q l : ℝ) := l*(1-q) + q^2/2

theorem lam_le {y : ℝ} (hy : 1 < y) (P : Finset ℕ) : lam P y ≤ tau P y := by
  apply mul_le_mul_of_nonneg_left (mass_mono _) (by norm_num)
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans
    (scale_inc hy (by linarith [a_half]))⟩

private theorem middle_bound {y t : ℝ} (hy : 1 < y) (lo : 1 ≤ t)
    {P : Finset ℕ} (sub : P ⊆ Nat.primesLE ⌊y⌋₊) :
    let A := initial P (scale y a)
    let L := P \ A
    let D := A \ initial P (scale y (1-a))
    pair ⌊scale y t⌋₊ D L ≤ mass D * ((5/3)*(t-1) + 8/log (scale y a)) := by
  let A := initial P (scale y a)
  let L := P \ A
  let D := A \ initial P (scale y (1-a))
  let z := scale y a
  let w := scale y (t-1+a)
  have lp := log_pos hy
  have ap := a_pos
  have hz : 1 < z := one_lt_exp_iff.mpr (mul_pos lp ap)
  have zw : z ≤ w := scale_inc hy (by linarith)
  have band : mass (primes z w) ≤ (5/3)*(t-1) + 8/log z := by
    have est := (abs_le.mp (harmonic hz zw)).2
    have eq : log w / log z = 1 + (t-1)/a := by
      unfold w z scale
      rw [log_exp,log_exp,mul_div_mul_left _ _ lp.ne']
      field_simp
      ring
    rw [eq] at est
    have bound : (t-1)/a ≤ (5/3)*(t-1) :=
      (div_le_iff₀ ap).mpr (by nlinarith [a_lower])
    have nn := div_nonneg (sub_nonneg.mpr lo) ap.le
    linarith [log_le_sub_one_of_pos (show 0 < 1+(t-1)/a by positivity)]
  dsimp only
  rw [pair,mass,sum_mul]
  apply sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (mass_mono ?_) band
  intro q hq
  obtain ⟨mem,prod⟩ := mem_filter.mp hq
  obtain ⟨qm,qn⟩ := mem_sdiff.mp mem
  obtain ⟨pm,pn⟩ := mem_sdiff.mp hp
  have qpr := Nat.prime_of_mem_primesLE (sub qm)
  have high : z < q := lt_of_not_ge fun h => qn (mem_filter.mpr ⟨qm,h⟩)
  have high' : scale y (1-a) < p := lt_of_not_ge fun h =>
    pn (mem_filter.mpr ⟨(mem_filter.mp pm).1,h⟩)
  apply mem_primes.mpr
  refine ⟨qpr,high,?_⟩
  apply le_of_mul_le_mul_left _ (scale_pos y (1-a))
  have le : (p:ℝ)*q ≤ scale y t := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr prod).trans (Nat.floor_le (scale_pos _ _).le)
  rw [show w = scale y (t-1+a) from rfl,← scale_add, show 1-a+(t-1+a) = t by ring]
  exact (mul_le_mul_of_nonneg_right high'.le (Nat.cast_nonneg _)).trans le

private theorem high_zero {y t : ℝ} (hy : 1 < y) (hi : t ≤ 2*a)
    (P : Finset ℕ) :
    let L := P \ initial P (scale y a)
    pair ⌊scale y t⌋₊ L L = 0 := by
  let L := P \ initial P (scale y a)
  have large (p : ℕ) (hp : p ∈ L) : scale y a < p :=
    lt_of_not_ge fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  apply sum_eq_zero
  intro p hp
  have eq : row ⌊scale y t⌋₊ L p = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨mem,prod⟩ := mem_filter.mp hq
    have gt := mul_lt_mul (large p hp) (large q mem).le (scale_pos _ _)
      ((scale_pos _ _).trans (large p hp)).le
    rw [← scale_add,← Nat.cast_mul] at gt
    exact gt.not_ge ((Nat.cast_le.mpr prod).trans
      ((Nat.floor_le (scale_pos _ _).le).trans (scale_inc hy (by linarith))))
  change _ * mass (row ⌊scale y t⌋₊ L p) = (0:ℝ)
  simp [eq,mass]

theorem short_pairs {y t e : ℝ} (hy : 1 < y) (lo : 1 ≤ t) (hi : t ≤ 2*a)
    {P : Finset ℕ} (sub : P ⊆ Nat.primesLE ⌊y⌋₊) (cross : 2*mass P ≤ 1+e)
    (small : 8/log (scale y a) ≤ e) (cap : tau P y ≤ 1) :
    I₂ P (scale y t)/2 ≤ front (tau P y) (lam P y) +
      (10/3)*(tau P y - lam P y)*(t-1) + 2*e := by
  let N := ⌊scale y t⌋₊
  let A := initial P (scale y a)
  let L := P \ A
  let E := initial P (scale y (1-a))
  let D := A \ E
  have ae : E ⊆ A := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans
      (scale_inc hy (by linarith [a_half]))⟩
  have al : Disjoint A L := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have ed : Disjoint E D := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have full : A ∪ L = P := union_sdiff_of_subset (filter_subset _ _)
  have smalls : E ∪ D = A := union_sdiff_of_subset ae
  have pe : pair N P P = pair N A A + 2*(pair N E L + pair N D L) := by
    have h : pair N L L = 0 := high_zero hy hi P
    rw [← pair_left ed,smalls,← full,pair_left al,pair_right al,pair_right al,
      pair_comm N L A,h]
    ring
  have eq₁ : mass L = mass P - mass A := by rw [← full, mass_union al];ring
  have eq₂ : mass D = mass A - mass E := by rw [← smalls, mass_union ed];ring
  have he : 0 ≤ e := le_trans (div_nonneg (by norm_num)
    (log_pos (one_lt_exp_iff.mpr (mul_pos (log_pos hy) a_pos))).le) small
  have middle := middle_bound hy lo sub
  dsimp only at middle
  have b : pair N D L ≤ mass D * ((5/3)*(t-1)+e) :=
    middle.trans (mul_le_mul_of_nonneg_left (by linarith) (mass_nonneg D))
  have u := pair_upper_mass E L N
  rw [eq₁] at u
  rw [eq₂] at b
  rw [I₂_pair (fun _ h => Nat.prime_of_mem_primesLE (sub h)), pe]
  have c := mul_le_mul_of_nonneg_left cross (mass_nonneg E)
  change 2*mass A ≤ 1 at cap
  change _ ≤ front (2*mass A) (2*mass E) + (10/3)*(2*mass A - 2*mass E)*(t-1)+2*e
  unfold front
  linarith only [c,b,u,pair_upper_mass A A N,mul_le_mul_of_nonneg_right cap he,
    mul_nonneg (mass_nonneg E) he]

end
end KiwiLean.R199.Crossing
