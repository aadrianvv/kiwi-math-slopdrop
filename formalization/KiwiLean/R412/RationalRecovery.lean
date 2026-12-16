import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! # Exact rational recovery from a short interval

Each recursive step removes its common integer part and inverts the
interval. The proof controls the number of steps using any supplied
positive numerator and denominator, not their coprimality.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Adaptive

def recoverFuel : ℕ → ℚ → ℚ → ℚ
  | 0, l, _ => l
  | fuel+1, l, u =>
      let k := ⌊l⌋₊
      if l = (k:ℚ) then k
      else if (k:ℚ)+1 ≤ u then (k:ℚ)+1
      else (k:ℚ) + (recoverFuel fuel (1/(u-k)) (1/(l-k)))⁻¹

def recover (B : ℕ) (l u : ℚ) : ℚ :=
  recoverFuel (2*(B+4)) l u

private theorem recoverFuel_bounds (fuel : ℕ) :
    ∀ {l u : ℚ} {a d : ℕ}, 1 ≤ l → 0 < d →
      l ≤ (a:ℚ)/d → (a:ℚ)/d ≤ u →
      (a+d)*2^fuel < 3^fuel →
      ∃ (c b : ℕ), 0 < c ∧ 0 < b ∧ c ≤ a ∧ b ≤ d ∧
        l ≤ (c:ℚ)/b ∧ (c:ℚ)/b ≤ u ∧ recoverFuel fuel l u = (c:ℚ)/b := by
  induction fuel with
  | zero =>
    intro l u a d hl hd hla hau hbudget
    simp only [pow_zero,mul_one] at hbudget
    omega
  | succ fuel ih =>
    intro l u a d hl hd hla hau hbudget
    let k := ⌊l⌋₊
    have hl0 : 0 ≤ l := zero_le_one.trans hl
    have hk : (k:ℚ) ≤ l := Nat.floor_le hl0
    have hk1 : 0 < k := Nat.pos_of_ne_zero (fun he => by
      have hh := Nat.lt_floor_add_one l
      change l < (k:ℚ)+1 at hh
      simp only [he,Nat.cast_zero,zero_add] at hh
      exact (not_lt_of_ge hl) hh)
    have hdl : 0 < (d:ℚ) := by exact_mod_cast hd
    have hd1 : (1:ℚ) ≤ d := by exact_mod_cast hd
    have hkr : 0 < (k:ℚ) := by exact_mod_cast hk1
    have hka : k*d ≤ a := by
      exact_mod_cast (le_div_iff₀ hdl).1 (hk.trans hla)
    by_cases hEq : l = (k:ℚ)
    · have hka' : k ≤ a := by
        exact (show k ≤ k*d by simpa using Nat.mul_le_mul_left k (show 1 ≤ d from hd)).trans hka
      refine ⟨k,1,hk1,by decide,hka',hd,by simpa only [Nat.cast_one,div_one] using hEq.le,
        by rw [Nat.cast_one, div_one, ← hEq]; exact hla.trans hau,?_⟩
      rw [recoverFuel]
      change (if l = (k:ℚ) then (k:ℚ) else _ ) = _
      rw [ite_eq_left hEq, Nat.cast_one, div_one]
    · have hkl : (k:ℚ) < l := lt_of_le_of_ne hk (Ne.symm hEq)
      have hka₂ : k*d < a := by
        exact_mod_cast (lt_div_iff₀ hdl).1 (hkl.trans_le hla)
      by_cases hU : (k:ℚ)+1 ≤ u
      · have hkLeft : l < (k:ℚ)+1 := Nat.lt_floor_add_one l
        have hka' : k+1 ≤ a := by
          have hkd : k ≤ k*d := by
            simpa using Nat.mul_le_mul_left k (show 1 ≤ d from hd)
          omega
        exact ⟨k+1,1,by omega,by decide,hka',hd,
          by simpa using hkLeft.le,by simpa using hU,by simp [recoverFuel,k,hEq,hU]⟩
      · have hupper : u < (k:ℚ)+1 := lt_of_not_ge hU
        let e := a-k*d
        have he : 0 < e := Nat.sub_pos_of_lt hka₂
        have heq : e+k*d = a := Nat.sub_add_cancel hka
        have hed : e < d := by
          have H : a < (k+1)*d := by
            exact_mod_cast (div_lt_iff₀ hdl).1 (hau.trans_lt hupper)
          dsimp [e]
          rw [Nat.succ_mul] at H
          omega
        have her : 0 < (e:ℚ) := by exact_mod_cast he
        have hEr : (e:ℚ)+(k:ℚ)*(d:ℚ) = (a:ℚ) := by exact_mod_cast heq
        have hfr : (a:ℚ)/d-k = (e:ℚ)/d := by
          rw [← hEr, add_div, mul_div_cancel_right₀ _ hdl.ne', add_sub_cancel_right]
        have hlk : 0 < l-k := sub_pos.mpr hkl
        have huk : 0 < u-k := sub_pos.mpr (hkl.trans_le (hla.trans hau))
        have hrecL : (1:ℚ) ≤ 1/(u-k) := (le_div_iff₀ huk).2 (by linarith)
        have hrecLo : 1/(u-k) ≤ (d:ℚ)/e := by
          rw [show (d:ℚ)/e = ((e:ℚ)/d)⁻¹ from (inv_div _ _).symm, ← hfr, one_div]
          exact inv_anti₀ (sub_pos.mpr (hkl.trans_le hla)) (sub_le_sub_right hau _)
        have hrecHi : (d:ℚ)/e ≤ 1/(l-k) := by
          rw [show (d:ℚ)/e = ((e:ℚ)/d)⁻¹ from (inv_div _ _).symm, ← hfr, one_div]
          exact inv_anti₀ hlk (sub_le_sub_right hla _)
        have hkd : d ≤ k*d := by simpa using Nat.mul_le_mul_right d hk1
        have hshrink : 3*(d+e) ≤ 2*(a+d) := by omega
        have hb : (d+e)*2^fuel < 3^fuel := by
          have H := Nat.mul_le_mul_right (2^fuel) hshrink
          have H' : 3*((d+e)*2^fuel) ≤ (a+d)*2^(fuel+1) := by
            rw [pow_succ 2, ← mul_assoc, mul_comm (2^fuel) 2, ← mul_assoc]
            simpa only [mul_assoc, mul_comm 2 (a+d)] using H
          have hfinal := H'.trans_lt hbudget
          rw [pow_succ 3, mul_comm (3^fuel) 3] at hfinal
          omega
        obtain ⟨c,b,hc,hb0,hcd,hbe,hLo,hHi,hout⟩ :=
          ih hrecL he hrecLo hrecHi hb
        have hcr : 0 < (c:ℚ) := by exact_mod_cast hc
        have hbr : 0 < (b:ℚ) := by exact_mod_cast hb0
        have hf : (k:ℚ)+(↑c/↑b:ℚ)⁻¹ = (↑(k*c+b):ℚ)/c := by
          push_cast
          rw [inv_div, add_div]
          field_simp [hcr.ne']
        have hpl : l ≤ (↑(k*c+b):ℚ)/c := by
          rw [← hf]
          have H := inv_anti₀ (div_pos hcr hbr) hHi
          rw [one_div, inv_inv] at H
          linarith
        have hpu : (↑(k*c+b):ℚ)/c ≤ u := by
          rw [← hf]
          have H := inv_anti₀ (one_div_pos.mpr huk) hLo
          rw [one_div, inv_inv] at H
          linarith
        have hnum : k*c+b ≤ a := by
          have kcle := Nat.mul_le_mul_left k hcd
          omega
        refine ⟨k*c+b,c,by omega,hc,hnum,hcd,hpl,hpu,?_⟩
        rw [recoverFuel]
        change (if l = (k:ℚ) then (k:ℚ) else
          if (k:ℚ)+1 ≤ u then (k:ℚ)+1 else
          (k:ℚ)+(recoverFuel fuel (1/(u-k)) (1/(l-k)))⁻¹) = _
        rw [ite_eq_right hEq, ite_eq_right hU, hout, hf]

private theorem denominator_gap_of_lt {a d b c B : ℕ}
    (hd : 0 < d) (hb : 0 < b) (hdB : d ≤ 2^B) (hbB : b ≤ 2^B)
    (hlt : (a:ℚ)/d < (c:ℚ)/b) :
    1/(2:ℚ)^(2*B) ≤ (c:ℚ)/b - (a:ℚ)/d := by
  have hdr : 0 < (d:ℚ) := by exact_mod_cast hd
  have hbr : 0 < (b:ℚ) := by exact_mod_cast hb
  have hx : a*b < c*d := by exact_mod_cast (div_lt_div_iff₀ hdr hbr).1 hlt
  have hx' : (1:ℚ) ≤ (c:ℚ)*d-(a:ℚ)*b := by
    have H : (a:ℚ)*b+1 ≤ (c:ℚ)*d := by exact_mod_cast (Nat.succ_le_of_lt hx)
    linarith
  have hdb : (d:ℚ)*b ≤ (2:ℚ)^(2*B) := by
    rw [two_mul,pow_add]
    exact mul_le_mul (by exact_mod_cast hdB) (by exact_mod_cast hbB)
      (Nat.cast_nonneg _) (by positivity)
  calc
    _ ≤ 1/((d:ℚ)*b) := one_div_le_one_div_of_le (mul_pos hdr hbr) hdb
    _ ≤ ((c:ℚ)*d-(a:ℚ)*b)/((d:ℚ)*b) :=
      div_le_div_of_nonneg_right hx' (by positivity)
    _ = _ := by field_simp [hdr.ne', hbr.ne']

private theorem starting_budget {a d B : ℕ} (ha : a ≤ 5*d) (hd : d ≤ 2^B) :
    (a+d)*2^(2*(B+4)) < 3^(2*(B+4)) := by
  have hsum : a+d ≤ 6*2^B := by
    have H := Nat.mul_le_mul_left 5 hd
    omega
  calc
    _ ≤ 6*2^B*2^(2*(B+4)) := Nat.mul_le_mul_right _ hsum
    _ = 1536 * (8:ℕ)^B := by
      rw [show 2*(B+4) = 2*B+8 by omega, pow_add, pow_mul 2 2 B]
      norm_num
      have hbase : (2:ℕ)^B * 4^B = 8^B := by rw [← mul_pow]; norm_num
      calc
        _ = 1536 * (2^B * 4^B) := by ring
        _ = _ := by rw [hbase]
    _ ≤ 1536 * (9:ℕ)^B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ < 6561 * (9:ℕ)^B := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by
      rw [show 2*(B+4) = 2*B+8 by omega,pow_add,pow_mul 3 2 B]
      norm_num
      ring

/-- An interval shorter than the reciprocal square of the height admits
at most one bounded-denominator rational. The algorithm finds that
rational using only linearly many interval inversions. -/
theorem recover_exact {B : ℕ} {l u q : ℚ}
    (hl : 1 ≤ l) (hu : u ≤ 5) (hq : l ≤ q ∧ q ≤ u)
    (hd : q.den ≤ 2^B) (ht : u-l < 1 / (2:ℚ)^(2*B)) :
    recover B l u = q := by
  let a := q.num.toNat
  let d := q.den
  have hq0 : 0 ≤ q := (zero_le_one.trans hl).trans hq.1
  have hnum : 0 ≤ q.num := Rat.num_nonneg.2 hq0
  have he : q = (a:ℚ)/d := by
    dsimp [a,d]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum, Rat.num_div_den]
  have hden : 0 < d := q.pos
  have hdenr : 0 < (d:ℚ) := by exact_mod_cast hden
  have ha : a ≤ 5*d := by
    have H : (a:ℚ)/d ≤ 5 := he ▸ hq.2.trans hu
    exact_mod_cast (div_le_iff₀ hdenr).1 H
  have hbudget := starting_budget ha hd
  obtain ⟨c,b,hc,hb,hca,hbd,hlo,hhi,hout⟩ :=
    recoverFuel_bounds (2*(B+4)) hl hden (he ▸ hq.1) (he ▸ hq.2) hbudget
  rw [recover,hout,he]
  have hbd' := hbd.trans hd
  rcases lt_trichotomy ((c:ℚ)/b) ((a:ℚ)/d) with h | h | h
  · have H := denominator_gap_of_lt hb hden hbd' hd h
    have upper : (a:ℚ)/d ≤ u := he ▸ hq.2
    exfalso
    linarith only [H,ht,upper,hlo]
  · exact h
  · have H := denominator_gap_of_lt hden hb hd hbd' h
    have lower : l ≤ (a:ℚ)/d := he ▸ hq.1
    exfalso
    linarith only [H,ht,hhi,lower]

/-- The sequence of interval inputs actually evaluated by the recursion. -/
def recoveryTrace : ℕ → ℚ → ℚ → List (ℚ × ℚ)
  | 0,l,u => [(l,u)]
  | fuel+1,l,u =>
      let k := ⌊l⌋₊
      (l,u) :: if l = (k:ℚ) then [] else if (k:ℚ)+1 ≤ u then []
        else recoveryTrace fuel (1/(u-k)) (1/(l-k))

theorem recoveryTrace_length_le (fuel : ℕ) (l u : ℚ) :
    (recoveryTrace fuel l u).length ≤ fuel+1 := by
  induction fuel generalizing l u with
  | zero => rfl
  | succ fuel ih =>
    rw [recoveryTrace,List.length_cons]
    split
    · simp
    · split
      · simp
      · exact Nat.succ_le_succ (ih _ _)

def RecoveryHeight (P : ℕ) (q : ℚ) : Prop :=
  ∃ (a d : ℕ), 0 < d ∧ a ≤ P ∧ d ≤ P ∧ q = (a:ℚ)/d

theorem inverse_sub_nat_height {P k : ℕ} {q : ℚ}
    (h : RecoveryHeight P q) (hl : (k:ℚ) < q) (hu : q < (k:ℚ)+1) :
    RecoveryHeight P (1/(q-k)) := by
  obtain ⟨a,d,hd,ha,hD,rfl⟩ := h
  have hdr : 0 < (d:ℚ) := by exact_mod_cast hd
  have hL : k*d < a := by exact_mod_cast (lt_div_iff₀ hdr).1 hl
  have hU : a < (k+1)*d := by exact_mod_cast (div_lt_iff₀ hdr).1 hu
  let e := a-k*d
  have he : 0 < e := Nat.sub_pos_of_lt hL
  have hed : e ≤ d := by rw [Nat.succ_mul] at hU; dsimp [e]; omega
  have heq : e+k*d = a := Nat.sub_add_cancel hL.le
  have hEr : (e:ℚ)+(k:ℚ)*(d:ℚ) = (a:ℚ) := by exact_mod_cast heq
  refine ⟨d,e,he,hD,hed.trans hD,?_⟩
  have H : (a:ℚ)/d-k = (e:ℚ)/d := by
    rw [← hEr, add_div, mul_div_cancel_right₀ _ hdr.ne', add_sub_cancel_right]
  rw [H, one_div, inv_div]

theorem recoveryTrace_bounded_height (fuel P : ℕ) {l u : ℚ}
    (hl : 1 ≤ l) (hlu : l ≤ u) (hL : RecoveryHeight P l) (hU : RecoveryHeight P u) :
    ∀ x ∈ recoveryTrace fuel l u, RecoveryHeight P x.1 ∧ RecoveryHeight P x.2 := by
  induction fuel generalizing l u with
  | zero =>
    intro x h
    simp only [recoveryTrace,List.mem_singleton] at h
    subst x
    exact ⟨hL,hU⟩
  | succ fuel ih =>
    intro x hx
    rw [recoveryTrace,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨hL,hU⟩
    split at hx
    · simp at hx
    · rename_i hNe
      split at hx
      · simp at hx
      · rename_i hNext
        let k := ⌊l⌋₊
        have hkl : (k:ℚ) < l := lt_of_le_of_ne (Nat.floor_le (zero_le_one.trans hl))
          (Ne.symm hNe)
        have hku : u < (k:ℚ)+1 := lt_of_not_ge hNext
        have hlk : 0 < l-k := sub_pos.mpr hkl
        have huk : 0 < u-k := sub_pos.mpr (hkl.trans_le hlu)
        have h1 : (1:ℚ) ≤ 1/(u-k) := (le_div_iff₀ huk).2 (by linarith)
        have h2 : (1:ℚ)/(u-k) ≤ 1/(l-k) := by
          rw [one_div,one_div]
          exact inv_anti₀ hlk (sub_le_sub_right hlu _)
        exact ih h1 h2 (inverse_sub_nat_height hU (hkl.trans_le hlu) hku)
          (inverse_sub_nat_height hL hkl (hlu.trans_lt hku)) x hx

#print axioms recoverFuel_bounds
#print axioms recover_exact
#print axioms recoveryTrace_length_le
#print axioms recoveryTrace_bounded_height

end KiwiLean.R412.Adaptive
