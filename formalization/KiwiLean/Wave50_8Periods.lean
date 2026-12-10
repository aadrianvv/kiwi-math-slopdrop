module

public import KiwiLean.Wave50_8Content
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Primitive word counts by the divisors of their cyclic periods. -/
@[expose] public section
namespace KiwiLean.Wave50_8Necklace

open Equiv Equiv.Perm Function Finset
open scoped BigOperators ArithmeticFunction.Moebius

variable {β : Type*} {n d m : ℕ}

def wordShift (w : Fin n → β) : Fin n → β :=
  w ∘ finRotate n

theorem wordShift_iter [NeZero n] (w : Fin n → β) (k : ℕ) (i : Fin n) :
    wordShift^[k] w i = w (Fin.ofNat n (i.val + k)) := by
  have iter (t : ℕ) (j : Fin n) : wordShift^[t] w j = w ((finRotate n ^ t) j) := by
    induction t generalizing j with
    | zero => simp
    | succ t ih =>
      rw [iterate_succ_apply', wordShift, comp_apply, ih, pow_succ, mul_apply]
  rw [iter, pow_rotate]

theorem wordShift_period [NeZero n] (w : Fin n → β) : IsPeriodicPt wordShift n w := by
  change wordShift^[n] w = w
  funext i
  rw [wordShift_iter]
  congr 1
  apply Fin.ext
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem profile_eq_wordShift [NeZero n] (w : Fin n → β) (i : Fin n) :
    ofLex (profile (finRotate n) w i) = wordShift^[i.val] w := by
  funext j
  change w ((finRotate n ^ j.val) i) = wordShift^[i.val] w j
  rw [pow_rotate, wordShift_iter, Nat.add_comm]

theorem primitive_iff_minimalPeriod [NeZero n] (w : Fin n → β) :
    Injective (profile (finRotate n) w) ↔ minimalPeriod wordShift w = n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp := wordShift_period w
  have hpos := hp.minimalPeriod_pos hn
  constructor
  · intro hi
    apply (hp.minimalPeriod_le hn).antisymm
    by_contra! h
    let a : Fin n := ⟨minimalPeriod wordShift w, h⟩
    have he : profile (finRotate n) w a = profile (finRotate n) w 0 := by
      apply ofLex.injective
      rw [profile_eq_wordShift, profile_eq_wordShift]
      exact (iterate_minimalPeriod (f := wordShift) (x := w)).trans (by simp)
    have hz := congrArg Fin.val (hi he)
    exact hpos.ne' hz
  · intro hp' i j he
    apply Fin.ext
    have hh := congrArg ofLex he
    rw [profile_eq_wordShift, profile_eq_wordShift] at hh
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (m := i.val) (n := j.val)
      (by rw [hp']; exact i.isLt) (by rw [hp']; exact j.isLt)).mp hh

private theorem repeatWord_mod [NeZero m] (w : Fin m → β) (i : Fin (d * m)) :
    repeatWord d w i = w (Fin.ofNat m i.val) := rfl

/-- Periodic words of length d*m with period dividing m are precisely repetitions. -/
@[no_expose] noncomputable def periodicWordEquiv [NeZero d] [NeZero m] :
    {w : Fin (d * m) → β // IsPeriodicPt wordShift m w} ≃ (Fin m → β) := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hdm := Nat.mul_pos hd hm
  letI : NeZero (d * m) := ⟨hdm.ne'⟩
  let lift (i : Fin m) : Fin (d * m) := ⟨i.val, i.isLt.trans_le (Nat.le_mul_of_pos_left m hd)⟩
  refine
    { toFun := fun w i => w.val (lift i)
      invFun := fun w => ⟨repeatWord d w, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change wordShift^[m] (repeatWord d w) = repeatWord d w
    funext i
    rw [wordShift_iter, repeatWord_mod, repeatWord_mod]
    congr 1
    apply Fin.ext
    simp [Nat.mod_mod_of_dvd _ (dvd_mul_left m d), Nat.add_mod_right]
  · intro w
    apply Subtype.ext
    funext i
    change w.val (lift i.modNat) = w.val i
    have he := w.property.iterate_mod_apply i.val
    have hh := congrFun he (0 : Fin (d * m))
    rw [wordShift_iter, wordShift_iter, Fin.val_zero, zero_add, zero_add] at hh
    have hleft : Fin.ofNat (d * m) (i.val % m) = lift i.modNat := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (lift i.modNat).isLt
    simpa only [hleft, Fin.ofNat_val_eq_self] using hh
  · intro w
    funext i
    change repeatWord d w (lift i) = w i
    rw [repeatWord_mod]
    exact congrArg w (Fin.ofNat_val_eq_self i)


/-- Fixed-content words whose cyclic period divides the specified shift. -/
abbrev PeriodicWords (block : Fin n → β) (shift : ℕ) :=
  {w : Words block // IsPeriodicPt wordShift shift w.val}

private theorem card_as_indicator {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Nat.card {a // P a} : ℤ) = ∑ a : α, if P a then 1 else 0 := by
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem mobius_sum (r : ℕ) :
    ∑ x ∈ r.divisors, μ x = if r = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f r)
    ArithmeticFunction.coe_zeta_mul_moebius
  simpa only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] using h

private theorem mobius_period_point [DecidableEq β] [NeZero n] (w : Fin n → β) :
    (∑ d ∈ n.divisors, μ d * (if IsPeriodicPt wordShift (n / d) w then 1 else 0)) =
      if minimalPeriod wordShift w = n then 1 else 0 := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let k := minimalPeriod wordShift w
  have hk : k ∣ n := (wordShift_period w).minimalPeriod_dvd
  have hkpos : 0 < k := (wordShift_period w).minimalPeriod_pos hn
  have hent : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hk) hkpos
  have hdiv : n.divisors.filter (fun d => k ∣ n / d) = (n / k).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hkd⟩
      rw [Nat.dvd_div_iff_mul_dvd hd, mul_comm, ← Nat.dvd_div_iff_mul_dvd hk] at hkd
      exact ⟨hkd, hent.ne'⟩
    · rintro ⟨hd, _⟩
      have hdn : d ∣ n := hd.trans (Nat.div_dvd_of_dvd hk)
      rw [Nat.dvd_div_iff_mul_dvd hk, mul_comm, ← Nat.dvd_div_iff_mul_dvd hdn] at hd
      exact ⟨⟨hdn, hn.ne'⟩, hd⟩
  have heq : n / k = 1 ↔ k = n := by
    constructor
    · intro he
      simpa [he] using Nat.mul_div_cancel' hk
    · intro he
      rw [he]
      exact Nat.div_self hn
  simp only [isPeriodicPt_iff_minimalPeriod_dvd, mul_ite, mul_one, mul_zero]
  change (∑ d ∈ n.divisors, if k ∣ n / d then μ d else 0) = if k = n then 1 else 0
  rw [← sum_filter, hdiv, mobius_sum]
  simp only [heq]

/-- Möbius inversion on the cyclic period of each word, with fixed word content throughout. -/
theorem primitiveWords_moebius [NeZero n] (cuts : Finset ℕ) :
    (Nat.card (PrimitiveWords (cutColor (n := n) cuts)) : ℤ) =
      ∑ d ∈ n.divisors,
        μ d * (Nat.card (PeriodicWords (cutColor (n := n) cuts) (n / d)) : ℤ) := by
  classical
  let block := cutColor (n := n) cuts
  let W := Words block
  let : Finite W := Finite.of_injective _ (wordsEquivIncreasingOnBlocks
    (cutColor_monotone (n := n) cuts)).injective
  let : Fintype W := Fintype.ofFinite W
  let prim : PrimitiveWords block ≃ {w : W // minimalPeriod wordShift w.val = n} :=
    { toFun := fun w => ⟨⟨w.val, w.property.1⟩, (primitive_iff_minimalPeriod w.val).mp w.property.2⟩
      invFun := fun w => ⟨w.val.val, w.val.property, (primitive_iff_minimalPeriod w.val.val).mpr w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (Nat.card (PrimitiveWords block) : ℤ) = ∑ d ∈ n.divisors,
    μ d * (Nat.card {w : W // IsPeriodicPt wordShift (n / d) w.val} : ℤ)
  rw [Nat.card_congr prim, card_as_indicator]
  simp_rw [card_as_indicator, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  exact (mobius_period_point w.val).symm


/-- Keeping the word content under restriction to a single period. -/
theorem periodicWords_count_repetitions [NeZero d] [NeZero m] (block : Fin (d*m) → β) :
    Nat.card (PeriodicWords block m) =
      Nat.card {w : Fin m → β // (List.ofFn (repeatWord d w)).Perm (List.ofFn block)} := by
  let flip : PeriodicWords block m ≃
      {w : {u : Fin (d*m) → β // IsPeriodicPt wordShift m u} //
        (List.ofFn w.val).Perm (List.ofFn block)} :=
    { toFun := fun w => ⟨⟨w.val.val, w.property⟩, w.val.property⟩
      invFun := fun w => ⟨⟨w.val.val, w.property⟩, w.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := periodicWordEquiv (β := β) (d := d) (m := m)
  exact Nat.card_congr (flip.trans (e.subtypeEquiv (fun x => by
    obtain ⟨w, rfl⟩ := e.symm.surjective x
    rw [e.apply_symm_apply]
    rfl)))

private theorem periodicWords_cut_div [NeZero n] {d : ℕ} (hd : d ∣ n) (cuts : Finset ℕ)
    (hvalid : ∀ i ∈ cuts, 0 < i ∧ i < n) :
    Nat.card (PeriodicWords (cutColor (n := n) cuts) (n / d)) =
      if ∀ i ∈ cuts, d ∣ i then Nat.card (Words (cutColor (n := n/d) (cuts.image (· / d)))) else 0 := by
  classical
  obtain ⟨m, rfl⟩ := hd
  have hn : 0 < d * m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hd0 := Nat.pos_of_mul_pos_right hn
  have hm0 := Nat.pos_of_mul_pos_left hn
  let : NeZero d := ⟨hd0.ne'⟩
  let : NeZero m := ⟨hm0.ne'⟩
  rw [Nat.mul_div_cancel_left m hd0, periodicWords_count_repetitions]
  have content := repeatWord_cut_content_iff hd0 cuts (fun j hj => (hvalid j hj).2)
  by_cases hc : ∀ i ∈ cuts, d ∣ i
  · rw [ite_eq_left hc]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun w => (content w).trans (and_iff_right hc))
  · rw [ite_eq_right hc]
    let : IsEmpty {w : Fin m → ℕ // (List.ofFn (repeatWord d w)).Perm (List.ofFn (cutColor cuts))} :=
      ⟨fun w => hc ((content w.val).mp w.property).1⟩
    exact Nat.card_of_isEmpty

/-- The exact divisor formula for cycles whose descent set is contained in the cuts. -/
theorem contained_Cycle_identity {n : ℕ} (hn : 0 < n) (cuts : Finset ℕ)
    (hvalid : ∀ i ∈ cuts, 0 < i ∧ i < n) :
    (n : ℤ) * (Nat.card {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ DescentsWithin p cuts} : ℤ) =
      ∑ d ∈ n.divisors.filter (fun d => ∀ i ∈ cuts, d ∣ i),
        μ d * (Nat.card {p : Perm (Fin (n / d)) // DescentsWithin p (cuts.image (· / d))} : ℤ) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  rw [← Int.natCast_mul, ← primitiveWords_count_cuts cuts, primitiveWords_moebius, sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [periodicWords_cut_div (Nat.mem_divisors.mp hd).1 cuts hvalid]
  by_cases hc : ∀ i ∈ cuts, d ∣ i
  · rw [ite_eq_left hc, ite_eq_left hc, words_count_cuts]
  · simp [hc]

#print axioms primitiveWords_moebius
#print axioms contained_Cycle_identity

end KiwiLean.Wave50_8Necklace
