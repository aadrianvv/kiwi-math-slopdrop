import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer package multiplicities for the triangular solve in §6, and the least
period of its target coefficient functions. The triangular package vectors, including
their two diagonal signs, are explicit inputs to the solve. -/
namespace KiwiLean.Wave3_7
noncomputable section

/-- An item is the row index and the choice of diagonal sign. -/
private def total (v : ℕ → Bool → ℕ → ℚ) (L : List (ℕ × Bool)) (j : ℕ) : ℚ :=
  (L.map fun t => v t.1 t.2 j).sum

private theorem total_repeat (v : ℕ → Bool → ℕ → ℚ) (L : List (ℕ × Bool)) (j t : ℕ) :
    total v (List.replicate t L).flatten j = (t:ℚ)*total v L j := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    simp only [List.replicate_succ,List.flatten_cons,total,List.map_append,List.sum_append] at *
    rw [ih,Nat.cast_succ]; ring

/-- Positive and negative diagonal entries let us select a nonnegative rational count
of one sign. Clearing its denominator gives a literal number of copies. -/
private theorem match_entry (a b x : ℚ) (ha : 0 < a) (hb : b < 0) :
    ∃ (s : Bool) (m D : ℕ), 0<D ∧ (m:ℚ)*(if s then a else b) = (D:ℚ)*x := by
  have clearDen (q : ℚ) (hq : 0 ≤ q) :
      ((q.num.toNat : ℕ) : ℚ) = (q.den : ℚ)*q := by
    have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
    have h : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hn
    calc
      _ = (q.num : ℚ) := by exact_mod_cast h
      _ = _ := by
        have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
        exact ((div_eq_iff hd).mp (Rat.num_div_den q)).trans (mul_comm ..)
  by_cases hx : 0 ≤ x
  · let q := x/a
    refine ⟨true,q.num.toNat,q.den,q.den_pos,?_⟩
    rw [clearDen q (div_nonneg hx ha.le)]
    change (q.den:ℚ)*q*a = _
    rw [mul_assoc,div_mul_cancel₀ _ ha.ne']
  · let q := x/b
    refine ⟨false,q.num.toNat,q.den,q.den_pos,?_⟩
    rw [clearDen q (div_nonneg_of_nonpos (le_of_not_ge hx) hb.le)]
    change (q.den:ℚ)*q*b = _
    rw [mul_assoc,div_mul_cancel₀ _ hb.ne]

/-- Every prescribed rational vector is realized, up to a common *positive integer*
factor, by a literal list of available triangular packages. Repeated entries count
as multiple copies; the initial contribution and the targets receive the same factor. -/
theorem integral_triangular_packages (N : ℕ) (v : ℕ → Bool → ℕ → ℚ)
    (diag : ∀ i<N, 0<v i true i ∧ v i false i<0)
    (tri : ∀ i<N, ∀ j, i<j → ∀ s, v i s j=0)
    (initial target : ℕ → ℚ) :
    ∃ (D : ℕ) (L : List (ℕ × Bool)), 0<D ∧ (∀ t ∈ L, t.1<N) ∧
      ∀ j<N, (D:ℚ)*initial j + (L.map fun t => v t.1 t.2 j).sum = (D:ℚ)*target j := by
  induction N generalizing initial target with
  | zero => exact ⟨1,[],by decide,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨s,m,D,hD,hm⟩ := match_entry _ _ (target n-initial n)
      (diag n n.lt_succ_self).1 (diag n n.lt_succ_self).2
    have hm' : (m:ℚ)*v n s n = (D:ℚ)*(target n-initial n) := by cases s <;> exact hm
    let B := List.replicate m (n,s)
    have hB (j) : total v B j = (m:ℚ)*v n s j := by simp [total,B]
    obtain ⟨e,L,he,hL,hj⟩ := ih (fun i hi => diag i (by omega))
      (fun i hi => tri i (by omega)) (fun j => (D:ℚ)*initial j + total v B j)
      (fun j => (D:ℚ)*target j)
    let L' := (List.replicate e B).flatten ++ L
    refine ⟨e*D,L',Nat.mul_pos he hD,?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · obtain ⟨b,hb,ht⟩ := List.mem_flatten.mp h
        have hb' := (List.mem_replicate.mp hb).2
        subst b
        have ht' := (List.mem_replicate.mp ht).2
        rw [ht']; simp
      · exact Nat.lt_succ_of_lt (hL t h)
    · intro j h
      change _ + total v L' j = _
      rw [show total v L' j = total v (List.replicate e B).flatten j + total v L j by simp [total,L',List.map_append]]
      rw [total_repeat,Nat.cast_mul]
      by_cases hjn : j<n
      · have hh := hj j hjn
        change _ + total v L j = _ at hh
        linarith only [hh]
      · have je : j=n := by omega
        subst j
        have hz : total v L n=0 := by
          apply List.sum_eq_zero
          intro z hz
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
          exact tri t.1 (by have := hL t ht; omega) n (hL t ht) t.2
        rw [hz,add_zero,hB,hm']
        ring

/-- The selected target retains least positive period p after adding a constant
and clearing a positive denominator. Zero phase alone detects every period. -/
theorem indicator_period_iff (p t : ℕ) (c a : ℚ) (ha : a ≠ 0) :
    (∀ k : ℕ, c+(if p ∣ k+t then a else 0) = c+(if p ∣ k then a else 0)) ↔ p ∣ t := by
  constructor
  · intro h
    specialize h 0
    by_contra ht
    simp [ht,ha] at h
  · intro ht k
    simp [Nat.dvd_add_left ht]

#print axioms integral_triangular_packages
#print axioms indicator_period_iff
end
end KiwiLean.Wave3_7
