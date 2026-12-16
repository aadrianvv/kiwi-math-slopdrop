import KiwiLean.R199.LateMass
import KiwiLean.R199.LevelSigns

/-!
# Counting signs supported on primes above the cube-root scale

No three marked factors, even with repetitions, can occur. For
each marked p the pair losses are therefore disjoint. The total
number of nonempty pair terms is negligible by the elementary
prime-counting bound at the residual scales N/p.
-/

namespace KiwiLean.R199.Upper

open Finset Filter
noncomputable section

private theorem Late.no_three {P : Finset ℕ} {N n p q r : ℕ} (late : Late N P)
    (hn : n ∈ segment N) (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) :
    ¬ p*(q*r) ∣ n := by
  intro d
  let v := min p (min q r)
  have mem : v ∈ P := by unfold v; simp only [Nat.min_def]; split_ifs <;> assumption
  have bound : v^3 ≤ p*(q*r) := by
    rw [show v^3 = v*(v*v) by ring]
    exact Nat.mul_le_mul (min_le_left _ _) (Nat.mul_le_mul
      ((min_le_right p _).trans (min_le_left q r)) ((min_le_right p _).trans (min_le_right q r)))
  obtain ⟨lo, hi⟩ := mem_Icc.mp hn
  exact (late.2 v mem).not_ge (bound.trans ((Nat.le_of_dvd lo d).trans hi))

private theorem Late.single {h : Sign} {N : ℕ} (late : Late N (h.negPrimes N)) :
    h.negative N ⊆ singleHit (h.negPrimes N) N := by
  let P := h.negPrimes N
  have one {m : ℕ} (mem : m ∈ segment N) (avoid : m ∉ hit P N) : h.value m = 1 := by
    have sub : h.asPhase.support N ⊆ P := by
      intro p hp
      obtain ⟨pr,ne⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨pr, (h.unit p).resolve_left fun e => ne (by
        change (h.value p:ℂ) = 1
        rw [e, Complex.ofReal_one])⟩
    have clean : m ∉ hit (h.asPhase.support N) N := by
      intro mark
      obtain ⟨p,hp,d⟩ := (mem_hit.mp mark).2
      exact avoid (mem_hit.mpr ⟨mem,p,sub hp,d⟩)
    exact Complex.ofReal_injective ((h.asPhase.one_of_avoids mem clean).trans
      Complex.ofReal_one.symm)
  intro n hn
  obtain ⟨mem, neg⟩ := h.mem_negative.mp hn
  have mark : n ∈ hit P N := by
    by_contra avoid
    have eq := one mem avoid
    linarith
  obtain ⟨p,hp,pd⟩ := (mem_hit.mp mark).2
  refine mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem,pd⟩,?_⟩⟩
  intro both
  obtain ⟨q,hq,pair⟩ := mem_biUnion.mp both
  have d := (mem_filter.mp pair).2
  obtain ⟨lo, hi⟩ := mem_Icc.mp mem
  have pp := Nat.prime_of_mem_primesLE (late.1 hp)
  have qp := Nat.prime_of_mem_primesLE (late.1 hq)
  have pos := Nat.mul_pos pp.pos qp.pos
  have mpos := Nat.div_pos (Nat.le_of_dvd lo d) pos
  have mseg : n/(p*q) ∈ segment N := mem_Icc.mpr ⟨mpos, (Nat.div_le_self _ _).trans hi⟩
  have clean : n/(p*q) ∉ hit P N := by
    intro hit
    obtain ⟨r, hr, div⟩ := (mem_hit.mp hit).2
    exact late.no_three mem hp hq hr (by
      rw [← mul_assoc]
      exact (Nat.mul_dvd_mul_left _ div).trans (dvd_of_eq (Nat.mul_div_cancel' d)))
  have eq := h.mul (p*q) (n/(p*q)) pos.ne' mpos.ne'
  rw [Nat.mul_div_cancel' d, h.mul _ _ pp.ne_zero qp.ne_zero,
    (h.mem_negPrimes.mp hp).2, (h.mem_negPrimes.mp hq).2, one mseg clean, neg] at eq
  norm_num at eq

private theorem Late.single_bound {P : Finset ℕ} {N p : ℕ} (late : Late N P) (hp : p ∈ P) :
    ((singleAt P N p).card:ℝ) ≤
      N*(p:ℝ)⁻¹ - N*((p:ℝ)⁻¹ * mass (row N P p)) + (row N P p).card := by
  let A := fun q => multiples (segment N) (p*q)
  let Q := row N P p
  have sep : Set.PairwiseDisjoint (Q : Set ℕ) A := by
    intro q hq r hr ne
    apply disjoint_left.mpr
    intro n n₁ n₂
    obtain ⟨mem, d⟩ := mem_filter.mp n₁
    have e := (mem_filter.mp n₂).2
    have pp := (Nat.prime_of_mem_primesLE (late.1 hp)).pos
    have qP := (mem_filter.mp hq).1
    have rP := (mem_filter.mp hr).1
    have cop := (Nat.coprime_primes (Nat.prime_of_mem_primesLE (late.1 qP))
      (Nat.prime_of_mem_primesLE (late.1 rP))).mpr ne
    have pn := (dvd_mul_right p q).trans d
    have div : q*r ∣ n/p := cop.mul_dvd_of_dvd_of_dvd
      ((Nat.mul_dvd_mul_iff_left pp).mp (by rwa [Nat.mul_div_cancel' pn]))
      ((Nat.mul_dvd_mul_iff_left pp).mp (by rwa [Nat.mul_div_cancel' pn]))
    exact late.no_three mem hp qP rP
      ((Nat.mul_dvd_mul_left _ div).trans (dvd_of_eq (Nat.mul_div_cancel' pn)))
  have sub : Q.biUnion A ⊆ multiples (segment N) p := by
    intro n hn
    obtain ⟨q, _, both⟩ := mem_biUnion.mp hn
    obtain ⟨mem, d⟩ := mem_filter.mp both
    exact mem_filter.mpr ⟨mem, (dvd_mul_right _ _).trans d⟩
  have left : singleAt P N p ⊆ multiples (segment N) p \ Q.biUnion A := by
    intro n hn
    obtain ⟨mem, no⟩ := mem_sdiff.mp hn
    refine mem_sdiff.mpr ⟨mem, ?_⟩
    intro h
    obtain ⟨q, mq, hq⟩ := mem_biUnion.mp h
    exact no (mem_biUnion.mpr ⟨q, (mem_filter.mp mq).1, hq⟩)
  have count := Nat.cast_le (α := ℝ) |>.mpr
    ((Nat.add_le_add_right (card_le_card left) (Q.biUnion A).card).trans_eq
      (card_sdiff_add_card_eq_card sub))
  rw [Nat.cast_add, card_biUnion sep, Nat.cast_sum] at count
  have floor : (N:ℝ)*((p:ℝ)⁻¹ * mass Q) - Q.card ≤ ∑ q ∈ Q, ((A q).card:ℝ) := by
    have c : (Q.card:ℝ) = ∑ _q ∈ Q, (1:ℝ) := by simp
    rw [c, mass, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro q _
    have eq := multiples_card (N:ℝ) (p*q)
    rw [Nat.floor_natCast] at eq
    unfold A
    rw [eq, Nat.cast_mul, ← mul_inv, ← div_eq_mul_inv]
    linarith [Nat.lt_floor_add_one ((N:ℝ)/((p:ℝ)*q))]
  linarith [multiples_bound N p]

private theorem Late.row_count {P : Finset ℕ} {N p M : ℕ} (hn : 1 < N)
    (late : Late N P) (hp : p ∈ P) {δ : ℝ} (dp : 0 < δ)
    (high : (M:ℝ) ≤ base N)
    (few : ∀ m ≥ M, ((Nat.primesLE m).card:ℝ) ≤ δ*m) :
    ((row N P p).card:ℝ) ≤ δ*N*(p:ℝ)⁻¹ := by
  have pp := (Nat.prime_of_mem_primesLE (late.1 hp)).pos
  have sub : row N P p ⊆ Nat.primesLE (N/p) := by
    intro q hq
    obtain ⟨mem, prod⟩ := mem_filter.mp hq
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le pp).mpr (by rwa [mul_comm]),
      Nat.prime_of_mem_primesLE (late.1 mem)⟩
  rcases (row N P p).eq_empty_or_nonempty with empty|⟨q,hq⟩
  · rw [empty,card_empty,Nat.cast_zero]; positivity
  have le : M ≤ q := by exact_mod_cast high.trans (late.above hn (mem_filter.mp hq).1).le
  have lim := few (N/p) (le.trans (Nat.le_of_mem_primesLE (sub hq)))
  refine ((Nat.cast_le.mpr (card_le_card sub)).trans lim).trans ?_
  rw [mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le dp.le

theorem late_count {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign, Late N (h.negPrimes N) →
      ((h.negative N).card : ℝ) ≤ N * (objective N (h.negPrimes N) + ε) := by
  have dp : 0 < ε/3 := by positivity
  obtain ⟨M, few⟩ := eventually_atTop.mp (eventually_few_primes dp)
  filter_upwards [eventually_gt_atTop 1, base_grows.eventually (eventually_ge_atTop (M:ℝ)),
    (Real.tendsto_log_atTop.comp base_grows).eventually (eventually_ge_atTop 8)]
    with N hn high big h late
  let P := h.negPrimes N
  apply le_trans (Nat.cast_le.mpr ((card_le_card late.single).trans card_biUnion_le))
  rw [Nat.cast_sum]
  have estimate (p : ℕ) (hp : p ∈ P) :
      ((singleAt P N p).card:ℝ) ≤
        N*(p:ℝ)⁻¹ - N*((p:ℝ)⁻¹ * mass (row N P p)) + (ε/3)*N*(p:ℝ)⁻¹ :=
    (late.single_bound hp).trans
      (add_le_add_right (late.row_count hn hp dp high few) _)
  apply le_trans (sum_le_sum estimate)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  change N*mass P - N*pair N P P + ε/3*N*mass P ≤ N*(objective N P + ε)
  have cost := mul_le_mul_of_nonneg_left (late.mass_bound hn big)
    (show 0 ≤ ε/3*N by positivity)
  unfold objective
  linarith

end
end KiwiLean.R199.Upper
