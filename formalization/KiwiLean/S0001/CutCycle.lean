import KiwiLean.S0001.CutHeatSetup
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs

/-! Aldous's known directed-cycle lower example. The exact expected hitting
and meeting times are proved in the same finite uniformization semantics as
the upper bound; their linear ratio is witnessed on all even cycle sizes. -/
open scoped BigOperators Topology
open Finset
noncomputable section
namespace KiwiLean.S0001.Cut.Cycle

variable (n : ℕ) [NeZero n] [Fact (1 < n)]

def jump (x z : ZMod n) : ℝ := if z = x + 1 then 1 else 0

def generator (x z : ZMod n) : ℝ := jump n x z - if x = z then 1 else 0

def hit (y x : ZMod n) : ℝ := (y-x).val

def quadratic (d : ℕ) : ℝ := (d : ℝ) * ((n : ℝ) - d) / 2

def meet (x : ZMod n × ZMod n) : ℝ := quadratic n (x.2-x.1).val

omit [NeZero n] in
lemma hn : 1 < n := Fact.out

omit [NeZero n] [Fact (1 < n)] in
lemma jump_nonneg : ∀ x z, 0 ≤ jump n x z := by
  intro x z
  unfold jump
  split <;> norm_num

omit [Fact (1 < n)] in
lemma jump_row_sum (x : ZMod n) : ∑ z, jump n x z = 1 := by simp [jump]

omit [NeZero n] in
lemma jump_ne_self (x : ZMod n) : jump n x x = 0 := by
  have hn1 : (1 : ZMod n) ≠ 0 := by
    intro he
    have := congrArg ZMod.val he
    simp [ZMod.val_one n] at this
  have hx : x ≠ x + 1 := by
    intro he
    have he' : (0 : ZMod n) = 1 := by
      exact add_left_cancel (show x + 0 = x + 1 by simp at he ⊢)
    exact hn1 he'.symm
  simp [jump, hx]

omit [Fact (1 < n)] in
lemma generator_isGenerator : IsGenerator (generator n) := by
  refine ⟨?_, ?_⟩
  · intro x z hx
    simpa [generator, hx] using jump_nonneg n x z
  · intro x
    simp [generator, Finset.sum_sub_distrib, jump_row_sum n x]

omit [NeZero n] in
lemma generator_jumpRates : jumpRates (generator n) = jump n := by
  funext x z
  by_cases hx : x = z
  · subst z; simp [jumpRates, jump_ne_self n]
  · simp [jumpRates, generator, hx]

omit [Fact (1 < n)] in
lemma jump_path : PathIrreducible (jump n) := by
  intro x z
  have hreach : ∀ k : ℕ, Relation.ReflTransGen (fun u v ↦ 0 < jump n u v) x (x+(k:ZMod n)) := by
    intro k
    induction k with
    | zero => simpa using Relation.ReflTransGen.refl (a := x)
    | succ k ih =>
      have he : 0 < jump n (x+(k:ZMod n)) (x+((k+1:ℕ):ZMod n)) := by
        simp [jump, Nat.cast_add, add_assoc]
      exact ih.tail he
  have hh := hreach (z-x).val
  simpa [ZMod.natCast_zmod_val, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hh

omit [NeZero n] [Fact (1 < n)] in
lemma hit_nonnegative : ∀ y x, 0 ≤ hit n y x := fun _ _ ↦ Nat.cast_nonneg _

lemma hit_max : (∀ y x, hit n y x ≤ (n : ℝ)-1) ∧ ∃ x y, hit n y x = (n : ℝ)-1 := by
  refine ⟨?_, ?_⟩
  · intro y x
    have hv := ZMod.val_lt (y-x)
    have hle : (y-x).val ≤ n-1 := by omega
    unfold hit
    have hn1 := hn n
    have hleR : ((y-x).val : ℝ) ≤ ((n-1 : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at hleR
    exact hleR
  · have hn1 := hn n
    refine ⟨0, ((n-1 : ℕ) : ZMod n), ?_⟩
    unfold hit
    rw [sub_zero, ZMod.val_natCast_of_lt (by omega : n-1<n)]
    rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one]

lemma val_sub_one (a : ZMod n) (ha : a ≠ 0) : (a-1).val = a.val-1 := by
  have hp : a.val ≠ 0 := fun h ↦ ha ((ZMod.val_eq_zero a).1 h)
  rw [ZMod.val_sub (show (1 : ZMod n).val ≤ a.val by rw [ZMod.val_one n]; omega), ZMod.val_one n]

lemma hit_poisson (y : ZMod n) : rateDirichlet (jump n) (hit n y) y := by
  refine ⟨by simp [hit], ?_⟩
  intro x hx
  have ha : y-x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hpos : 1 ≤ (y-x).val := by
    have hn0 : (y-x).val ≠ 0 := fun h ↦ ha ((ZMod.val_eq_zero _).1 h)
    omega
  have he : (∑ z, jump n x z * (hit n y x - hit n y z)) =
      hit n y x - hit n y (x+1) := by simp [jump, ite_mul]
  rw [he]
  change ((y-x).val : ℝ) - ((y-(x+1)).val : ℝ) = 1
  rw [sub_add_eq_sub_sub, val_sub_one n _ ha, Nat.cast_sub hpos, Nat.cast_one]
  ring

omit [NeZero n] [Fact (1 < n)] in
lemma quadratic_zero : quadratic n 0 = 0 := by simp [quadratic]

omit [NeZero n] [Fact (1 < n)] in
lemma quadratic_n : quadratic n n = 0 := by simp [quadratic]

lemma quadratic_add_one (a : ZMod n) :
    quadratic n (a+1).val = quadratic n (a.val+1) := by
  have hv := ZMod.val_lt a
  by_cases h : a.val+1 < n
  · rw [ZMod.val_add_of_lt (show a.val + (1 : ZMod n).val < n by rw [ZMod.val_one n]; exact h),
      ZMod.val_one n]
  · have he : a.val+1 = n := by omega
    rw [ZMod.val_add, ZMod.val_one n, he, Nat.mod_self, quadratic_zero, quadratic_n]

omit [NeZero n] [Fact (1 < n)] in
lemma quadratic_second_difference (d : ℕ) (hd : 1 ≤ d) :
    2 * quadratic n d - quadratic n (d-1) - quadratic n (d+1) = 1 := by
  unfold quadratic
  rw [Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
  ring

omit [Fact (1 < n)] in
lemma meet_nonnegative : ∀ x, 0 ≤ meet n x := by
  intro x
  have hv := ZMod.val_lt (x.2-x.1)
  have hle : ((x.2-x.1).val : ℝ) ≤ n := by exact_mod_cast hv.le
  unfold meet quadratic
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hle)) (by norm_num)

omit [NeZero n] [Fact (1 < n)] in
lemma meet_boundary : ∀ x, x.1 = x.2 → meet n x = 0 := by
  intro x hx
  simp [meet, hx, quadratic]

omit [Fact (1 < n)] in
lemma pairJump_row_sum (x : ZMod n × ZMod n) : ∑ z, PairHitting.pairRates (jump n) x z = 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [PairHitting.pairRates, jump, Finset.sum_add_distrib]
  have h1 : (∑ x_1 : ZMod n, ∑ x_2 : ZMod n, if x.2 = x_2 then (if x_1 = x.1+1 then (1:ℝ) else 0) else 0) = 1 := by simp
  have h2 : (∑ x_1 : ZMod n, ∑ x_2 : ZMod n, if x.1 = x_1 then (if x_2 = x.2+1 then (1:ℝ) else 0) else 0) = 1 := by
    rw [Finset.sum_comm]
    simp
  rw [h1,h2]
  norm_num

omit [Fact (1 < n)] in
lemma pairJump_action (x : ZMod n × ZMod n) (f : ZMod n × ZMod n → ℝ) :
    ∑ z, PairHitting.pairRates (jump n) x z * (f x - f z) =
      (f x - f (x.1+1,x.2)) + (f x - f (x.1,x.2+1)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [PairHitting.pairRates, jump, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    one_mul]
  simp

lemma meet_poisson : ∀ x : ZMod n × ZMod n, x.1 ≠ x.2 →
    (∑ z, PairHitting.pairRates (jump n) x z * (meet n x - meet n z)) = 1 := by
  intro x hx
  rw [pairJump_action]
  have ha : x.2-x.1 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hpos : 1 ≤ (x.2-x.1).val := by
    have hn0 : (x.2-x.1).val ≠ 0 := fun h ↦ ha ((ZMod.val_eq_zero _).1 h)
    omega
  have h1 : x.2 - (x.1 + 1) = x.2-x.1-1 := by ring
  have h2 : (x.2 + 1) - x.1 = x.2-x.1+1 := by ring
  simp only [meet, h1, h2, val_sub_one n _ ha, quadratic_add_one]
  linarith [quadratic_second_difference n (x.2-x.1).val hpos]

/-- These explicit Poisson solutions give the actual uniformized expectations
    (not merely test functions). -/
theorem hit_actual (y x : ZMod n) :
    HasSum (fun k ↦ HittingSeries.evolve
      (HittingSeries.step (Uniformization.transition (jump n) (fun _ ↦ 1) 1) y)
      k (HittingSeries.alive y) x / 1) (hit n y x) :=
  Uniformization.uniformization_hitting_series (jump n) (fun _ ↦ 1) (hit n y) 1 y
    (jump_nonneg n) (fun _ ↦ zero_lt_one) zero_lt_one
    (fun z ↦ by simp [jump_row_sum n z]) (hit_nonnegative n y) (hit_poisson n y).1
    (hit_poisson n y).2 x

theorem meet_actual (x : ZMod n × ZMod n) :
    HasSum (fun k ↦ HittingSeries.evolve
      (SetSeries.step (Uniformization.transition (PairHitting.pairRates (jump n)) (fun _ ↦ 1) 2)
        PairHitting.diagonal)
      k (SetSeries.alive PairHitting.diagonal) x / 2) (meet n x) :=
  PairHitting.pair_hitting_series (jump n) (jump_nonneg n) (meet n) 2 (by norm_num)
    (fun z ↦ (pairJump_row_sum n z).le) (meet_nonnegative n) (meet_boundary n) (meet_poisson n) x

omit [NeZero n] in
/-- On every even cycle with n=2k, the antipodal pair meets at mean n²/8.
    Since worst single-chain hitting time is n−1, this witnesses a linear
    lower order of the meeting-to-hitting ratio. -/
theorem even_cycle_sharp (k : ℕ) (hk : n = 2*k) :
    meet n (0, (k : ZMod n)) = (n : ℝ)^2/8 ∧
    (n : ℝ)*((n : ℝ)-1)/8 ≤ meet n (0,(k : ZMod n)) := by
  have hlt : k < n := by have := hn n; omega
  have he : meet n (0,(k:ZMod n)) = (n : ℝ)^2/8 := by
    unfold meet quadratic
    simp only [sub_zero, ZMod.val_natCast_of_lt hlt]
    have hn' : (n : ℝ) = 2*(k : ℝ) := by exact_mod_cast hk
    rw [hn']
    ring
  refine ⟨he, ?_⟩
  rw [he]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]


omit [NeZero n] [Fact (1 < n)] in
lemma meet_upper : ∀ x, meet n x ≤ (n:ℝ)^2/8 := by
  intro x
  unfold meet quadratic
  nlinarith [sq_nonneg (((x.2-x.1).val : ℝ)-(n:ℝ)/2)]

omit [NeZero n] in
/-- The worst meeting time on every even cycle equals n²/8. -/
theorem even_cycle_max (k : ℕ) (hk : n = 2*k) :
    (∀ x, meet n x ≤ (n:ℝ)^2/8) ∧ ∃ x, meet n x = (n:ℝ)^2/8 :=
  ⟨meet_upper n, ⟨(0,(k:ZMod n)), (even_cycle_sharp n k hk).1⟩⟩

end KiwiLean.S0001.Cut.Cycle
#print axioms KiwiLean.S0001.Cut.Cycle.generator_isGenerator
#print axioms KiwiLean.S0001.Cut.Cycle.jump_path
#print axioms KiwiLean.S0001.Cut.Cycle.hit_actual
#print axioms KiwiLean.S0001.Cut.Cycle.meet_actual
#print axioms KiwiLean.S0001.Cut.Cycle.even_cycle_sharp

#print axioms KiwiLean.S0001.Cut.Cycle.hit_max
#print axioms KiwiLean.S0001.Cut.Cycle.even_cycle_max
