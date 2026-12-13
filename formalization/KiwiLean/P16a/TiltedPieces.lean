module

public import KiwiLean.P16a.TiltedCoverBasic
public import KiwiLean.P16a.TiltedProfile
import KiwiLean.P16a.TiltedCover

/-! Separating the two largest primes and the tail of a tilted profile. -/

@[expose] public section
namespace KiwiLean.P16a.Tilted
open Real Finset

/-- Uniform negative log weight bound for a rounded profile. -/
noncomputable def cost (L d A B : ℝ) (r : ℕ) : ℝ :=
  L - L/r - (A+B)/2 - (|A-L/r|+|B-L/r|)/100 -
    ((r:ℝ)-2)*(d+10000-penalty L d r) + 10

/-- For a support with at least three primes above the cutoff, remove its
two largest primes. The remaining large primes have total selection
probability at least the exponential of the negative profile cost. -/
theorem pieces {n : ℕ} {d : ℝ} {P : Finset ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hp : P ⊆ Nat.primesLE n.sqrt)
    (hm : ∏ p ∈ P, p ≤ n) (hc : P.card ≤ reserve d)
    (h3 : 3 ≤ (P.filter fun p : ℕ => exp (d+10000) < p).card) :
    ∃ x y : ℕ, ∃ T : Finset ℕ, x.Prime ∧ y.Prime ∧ y ≤ x ∧ exp (d+10000) < y ∧
      x ≤ n.sqrt ∧ T ⊆ P ∧ (∀ p ∈ T, exp (d+10000) < p) ∧ T.card ≤ reserve d ∧
      P ⊆ {x,y} ∪ (T ∪ Nat.primesLE ⌊exp (d+10000)⌋₊) ∧
      let A := ⌈log x⌉₊
      let B := ⌈log y⌉₊
      let r := T.card + 2
      3 ≤ r ∧ (r:ℝ) ≤ log n + 1 ∧ 0 ≤ cost (log n) d A B r ∧
        exp (-cost (log n) d A B r) ≤ ∏ p ∈ T, weight (log n) d r p := by
  let Q := P.filter fun p : ℕ => exp (d+10000) < p
  have hQ : Q ⊆ P := filter_subset _ _
  have hprime (p : ℕ) (h : p ∈ P) := Nat.prime_of_mem_primesLE (hp h)
  have hpos (p : ℕ) (h : p ∈ P) : 0 < (p:ℝ) := Nat.cast_pos.mpr (hprime p h).pos
  have hlog (p : ℕ) (h : p ∈ Q) : d+10000 ≤ log p :=
    (le_log_iff_exp_le (hpos p (hQ h))).mpr (mem_filter.mp h).2.le
  have hsum : ∑ p ∈ Q, log p ≤ log n := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hQ
      (fun p h _ => log_nonneg (Nat.one_le_cast.mpr (hprime p h).pos))) ?_
    rw [← log_prod (fun p h => (hpos p h).ne'),
      log_le_log_iff (prod_pos hpos) (Nat.cast_pos.mpr hn)]
    have hh := Nat.cast_le (α := ℝ) |>.mpr hm
    rw [Nat.cast_prod] at hh
    exact hh
  have hsize : (Q.card:ℝ) ≤ log n := by
    have h := card_nsmul_le_sum Q (fun p : ℕ => log p) 1
      (fun p hp => by linarith only [hlog p hp, hd])
    rw [nsmul_eq_mul,mul_one] at h
    exact h.trans hsum
  change 3 ≤ Q.card at h3
  obtain ⟨x,hx,hmax⟩ := Q.exists_max_image id (card_pos.mp (by omega))
  have hcx := card_erase_add_one hx
  obtain ⟨y,hy,hnext⟩ := (Q.erase x).exists_max_image id (card_pos.mp (by omega))
  let T := (Q.erase x).erase y
  have hcy : T.card + 1 = (Q.erase x).card := card_erase_add_one hy
  have hyQ := (mem_erase.mp hy).2
  have hT : T ⊆ Q := (erase_subset _ _).trans (erase_subset _ _)
  have hbig (p : ℕ) (h : p ∈ T) : exp (d+10000) < p := (mem_filter.mp (hT h)).2
  have hyx : y ≤ x := hmax y hyQ
  refine ⟨x,y,T,hprime x (hQ hx),hprime y (hQ hyQ),hyx,(mem_filter.mp hyQ).2,
    Nat.le_of_mem_primesLE (hp (hQ hx)),hT.trans hQ,hbig,
    (card_le_card (hT.trans hQ)).trans hc,?_,?_⟩
  · intro p h
    by_cases hxy : p ∈ ({x,y} : Finset ℕ)
    · exact mem_union_left _ hxy
    refine mem_union_right _ ?_
    by_cases hq : exp (d+10000) < p
    · simp only [mem_insert,mem_singleton,not_or] at hxy
      exact mem_union_left _ (mem_erase.mpr
        ⟨hxy.2,mem_erase.mpr ⟨hxy.1,mem_filter.mpr ⟨h,hq⟩⟩⟩)
    exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨Nat.le_floor (not_lt.mp hq),hprime p h⟩)
  intro A B r
  have hr : r = Q.card := by unfold r; omega
  have hr3 : 3 ≤ r := by omega
  have htail (p : ℕ) (h : p ∈ T) : p.Prime ∧ p ≤ y :=
    ⟨hprime p (hQ (hT h)),hnext p (mem_erase.mp h).2⟩
  have htotal : log x + log y + ∑ p ∈ T, log p ≤ log n := by
    unfold T
    rw [add_assoc,add_sum_erase _ (fun p : ℕ => log p) hy,
      add_sum_erase _ (fun p : ℕ => log p) hx]
    exact hsum
  have hprod : exp (-cost (log n) d A B r) ≤ ∏ p ∈ T, weight (log n) d r p :=
    profile hr3 rfl htail (hlog y hyQ) (by linarith) (log_le_log (hpos y (hQ hyQ))
      (Nat.cast_le.mpr hyx)) htotal
  refine ⟨hr3,by rw [hr]; linarith only [hsize],?_,hprod⟩
  have hprob (p) (h : p ∈ T) : weight (log n) d r p ∈ Set.Icc (0:ℝ) 1 :=
    probability hd (hbig p h)
  have hupper := prod_le_one₀ (s := T) (f := weight (log n) d r)
    (fun p h => (hprob p h).1) (fun p h => (hprob p h).2)
  exact neg_nonpos.mp (exp_le_one_iff.mp (hprod.trans hupper))

end KiwiLean.P16a.Tilted
