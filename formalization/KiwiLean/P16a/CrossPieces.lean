module

public import KiwiLean.P16a.CrossProfile
public import KiwiLean.P16a.TiltedCoverBasic

/-! Splitting a crossover label into its two largest entries and its tail. -/

@[expose] public section
namespace KiwiLean.P16a.Cross
open Real Finset

/-- A label is either a single support with budget L or the union of two
supports, each with half of the total budget L'. -/
def Valid (L D d L' : ℝ) (Q : Finset ℕ) : Prop :=
  (L' = L ∧ d = L/3-D ∧ ∑ p ∈ Q, log p ≤ L) ∨
    (((L' = 2*(L-(L/3+0.8*D)) ∧ d = L/3-D) ∨
      (L' = 2*(L-(L/3+D)+100) ∧ d = L/3-1.25*D)) ∧
      ∃ B C : Finset ℕ, Q = B ∪ C ∧ (∑ p ∈ B, log p) ≤ L'/2 ∧ (∑ p ∈ C, log p) ≤ L'/2)

variable {L D d L' : ℝ} {Q : Finset ℕ}

theorem Valid.bounds (h : Valid L D d L' Q) (hD : 10^8 ≤ D) (hDL : D ≤ 0.18*L) :
    L/10 ≤ d ∧ d ≤ L/3 ∧ L/2 ≤ L' ∧ L' ≤ 2*L := by
  rcases h with ⟨hl,hd,_⟩|⟨⟨hl,hd⟩|⟨hl,hd⟩,_⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem Valid.sum_le (h : Valid L D d L' Q) (hp : ∀ p ∈ Q, 0 ≤ log p) :
    ∑ p ∈ Q, log p ≤ L' := by
  rcases h with ⟨rfl,_,hh⟩|⟨_,B,C,rfl,hB,hC⟩
  · exact hh
  have hi : 0 ≤ ∑ p ∈ B ∩ C, log p :=
    sum_nonneg fun p h => hp p (mem_union_left _ (mem_inter.mp h).1)
  linarith only [hi,hB,hC,sum_union_inter (s₁ := B) (s₂ := C) (f := fun p : ℕ => log p)]

/-- If three entries belong to two supports, one support omits at most
one entry. Deleting the largest entry is at least as effective. -/
private theorem smaller_pair {x : ℕ} {B C : Finset ℕ} (hQ : Q = B ∪ C)
    (hB : ∑ p ∈ B, log p ≤ L'/2) (hC : ∑ p ∈ C, log p ≤ L'/2)
    (hc : Q.card = 3) (hx : x ∈ Q) (hx₀ : 0 ≤ log x)
    (hm : ∀ p ∈ Q, log p ≤ log x) : ∑ p ∈ Q.erase x, log p ≤ L'/2 := by
  obtain ⟨R,hR,hr,hs⟩ : ∃ R ⊆ Q, 2 ≤ R.card ∧ ∑ p ∈ R, log p ≤ L'/2 := by
    subst Q
    have := card_union_le B C
    by_cases h : 2 ≤ B.card
    · exact ⟨B,subset_union_left,h,hB⟩
    exact ⟨C,subset_union_right,by omega,hC⟩
  have hdiff : ((Q \ R).card:ℝ) ≤ 1 := by
    have := card_sdiff_add_card_eq_card hR
    exact_mod_cast (show (Q \ R).card ≤ 1 by omega)
  have he := sum_le_card_nsmul (Q \ R) (fun p : ℕ => log p) (log x)
    (fun p h => hm p (mem_sdiff.mp h).1)
  rw [nsmul_eq_mul] at he
  linarith only [hs,he,mul_le_mul_of_nonneg_right hdiff hx₀,
    sum_sdiff (f := fun p : ℕ => log p) hR,add_sum_erase Q (fun p : ℕ => log p) hx]

private theorem reserve_large (hd : 0 < d) : 20 ≤ Tilted.reserve d := by
  unfold Tilted.reserve
  have hh : 20*d ≤ 10^10 * exp (d+10000) := by
    linarith only [add_one_le_exp (d+10000),hd]
  exact_mod_cast ((le_div_iff₀ hd).mpr hh).trans (Nat.le_ceil _)

/-- Record the two largest primes and the remaining large primes of a
valid crossover label. The same profile estimate applies to all types. -/
theorem pieces {n : ℕ} {P : Finset ℕ}
    (hD : 10^8 ≤ D) (hDL : D ≤ 0.18*L) (hp : P ⊆ Nat.primesLE n) :
    let Q := P.filter fun p : ℕ => exp (d+10000) < p
    3 ≤ Q.card → (∀ p ∈ Q, log p ≤ L/3+0.8*D) → Valid L D d L' Q →
    ∃ x y : ℕ, ∃ T : Finset ℕ, x.Prime ∧ y.Prime ∧ y ≤ x ∧ exp (d+10000) < y ∧
      log x ≤ L/3+0.8*D ∧ T ⊆ P ∧ (∀ p ∈ T, exp (d+10000) < p) ∧
      T.card ≤ Tilted.reserve d ∧ P ⊆ {x,y} ∪ (T ∪ Nat.primesLE ⌊exp (d+10000)⌋₊) ∧
      let A := ⌈log x⌉₊
      let B := ⌈log y⌉₊
      let r := T.card + 2
      3 ≤ r ∧ r ≤ 20 ∧ 0 ≤ cost L D L' A B r ∧
        exp (-cost L D L' A B r) ≤ ∏ p ∈ T, Tilted.weight (ref L L' r) d r p := by
  intro Q h3 hX hv
  obtain ⟨hd,_,_,hl⟩ := hv.bounds hD hDL
  have hd₀ : 0 < d := by linarith only [hd,hD,hDL]
  have hQ : Q ⊆ P := filter_subset _ _
  have hprime (p : ℕ) (h : p ∈ P) := Nat.prime_of_mem_primesLE (hp h)
  have hpos (p : ℕ) (h : p ∈ Q) : 0 < (p:ℝ) := Nat.cast_pos.mpr (hprime p (hQ h)).pos
  have hlog (p : ℕ) (h : p ∈ Q) : d+10000 ≤ log p :=
    (le_log_iff_exp_le (hpos p h)).mpr (mem_filter.mp h).2.le
  have hnn (p : ℕ) (h : p ∈ Q) : 0 ≤ log p := by linarith only [hlog p h,hd₀]
  have hsum := hv.sum_le hnn
  have hsize : Q.card ≤ 20 := by
    have h := card_nsmul_le_sum Q (fun p : ℕ => log p) (d+10000) hlog
    rw [nsmul_eq_mul] at h
    suffices (Q.card:ℝ) ≤ 20 by exact_mod_cast this
    apply (mul_le_mul_iff_left₀ (show 0 < d+10000 by positivity)).mp
    linarith only [h,hsum,hl,hd]
  obtain ⟨x,hx,hmax⟩ := Q.exists_max_image id (card_pos.mp (by omega))
  have hcx := card_erase_add_one hx
  obtain ⟨y,hy,hnext⟩ := (Q.erase x).exists_max_image id (card_pos.mp (by omega))
  let T := (Q.erase x).erase y
  have hcy : T.card + 1 = (Q.erase x).card := card_erase_add_one hy
  have hyQ := (mem_erase.mp hy).2
  have hT : T ⊆ Q := (erase_subset _ _).trans (erase_subset _ _)
  have hbig (p : ℕ) (h : p ∈ T) : exp (d+10000) < p := (mem_filter.mp (hT h)).2
  have hyx : y ≤ x := hmax y hyQ
  have hm (p : ℕ) (h : p ∈ Q) : log p ≤ log x :=
    log_le_log (hpos p h) (Nat.cast_le.mpr (hmax p h))
  refine ⟨x,y,T,hprime x (hQ hx),hprime y (hQ hyQ),hyx,(mem_filter.mp hyQ).2,
    hX x hx,hT.trans hQ,hbig,
    (card_le_card hT).trans (hsize.trans (reserve_large hd₀)),?_,?_⟩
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
  have hr20 : r ≤ 20 := by omega
  have htail (p : ℕ) (h : p ∈ T) : p.Prime ∧ p ≤ y ∧ d+10000 ≤ log p :=
    ⟨hprime p (hQ (hT h)),hnext p (mem_erase.mp h).2,hlog p (hT h)⟩
  have ht : log y + ∑ p ∈ T, log p = ∑ p ∈ Q.erase x, log p :=
    add_sum_erase _ (fun p : ℕ => log p) hy
  have htotal : log x + log y + ∑ p ∈ T, log p ≤ L' := by
    rw [add_assoc,ht,add_sum_erase _ (fun p : ℕ => log p) hx]
    exact hsum
  refine ⟨hr3,hr20,profile hD hDL hr3 hr20 rfl htail (hlog y hyQ) (hm y hyQ)
    (hX x hx) htotal ?_⟩
  rcases hv with ⟨hL,hd',_⟩|⟨hcase,B,C,hq,hB,hC⟩
  · exact Or.inl ⟨hL,hd'⟩
  refine Or.inr ⟨hcase,fun h => ?_⟩
  rw [ht]
  exact smaller_pair hq hB hC (hr.symm.trans h) hx (hnn x hx) hm

end KiwiLean.P16a.Cross
