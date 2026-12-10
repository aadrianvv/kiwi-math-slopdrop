module

public import KiwiLean.AuditA3Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Binomial
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-! The translated-block bound and the saturation threshold for monic integer polynomials. -/

@[expose] public section

namespace KiwiLean.AuditA3

open Finset Polynomial

private theorem prod_dvd_factorial_of_inj {s : Finset ℕ} {g : ℕ → ℕ} {n : ℕ}
    (hinj : Set.InjOn g s) (hg : ∀ i ∈ s, g i < n) :
    (∏ i ∈ s, (g i + 1)) ∣ n.factorial := by
  rw [← Finset.prod_range_add_one_eq_factorial, ← Finset.prod_image (f := (· + 1)) hinj]
  apply Finset.prod_dvd_prod_of_subset
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_range.mpr (hg i hi)

private theorem natAbs_prod (s : Finset ℕ) (g : ℕ → ℤ) :
    (∏ j ∈ s, g j).natAbs = ∏ j ∈ s, (g j).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.prod_insert hj, Int.natAbs_mul, ih]

private theorem int_nodal_dvd_factorial {s : Finset ℕ} {L i : ℕ}
    (hs : s ⊆ range L) (hi : i ∈ s) :
    (∏ j ∈ s.erase i, ((i : ℤ) - j)) ∣ ((L - 1).factorial : ℤ) := by
  classical
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  rw [natAbs_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not _ (· < i)]
  have hbelow : (∏ j ∈ (s.erase i).filter (· < i), ((i : ℤ) - j).natAbs) ∣ i.factorial := by
    have heq : (∏ j ∈ (s.erase i).filter (· < i), ((i : ℤ) - j).natAbs) =
        ∏ j ∈ (s.erase i).filter (· < i), (i - j - 1 + 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji := (Finset.mem_filter.mp hj).2
      rw [← Int.natCast_sub hji.le, Int.natAbs_natCast]
      omega
    rw [heq]
    apply prod_dvd_factorial_of_inj
    · intro j hj k hk he
      have hj' := (Finset.mem_filter.mp hj).2
      have hk' := (Finset.mem_filter.mp hk).2
      change i - j - 1 = i - k - 1 at he
      omega
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      omega
  have habove : (∏ j ∈ (s.erase i).filter (fun j => ¬j < i), ((i : ℤ) - j).natAbs) ∣
      (L - 1 - i).factorial := by
    have hlt : ∀ j ∈ (s.erase i).filter (fun j => ¬j < i), i < j := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hne := (Finset.mem_erase.mp hj'.1).1
      omega
    have heq : (∏ j ∈ (s.erase i).filter (fun j => ¬j < i), ((i : ℤ) - j).natAbs) =
        ∏ j ∈ (s.erase i).filter (fun j => ¬j < i), (j - i - 1 + 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hij := hlt j hj
      rw [show (i : ℤ) - j = -((j : ℤ) - i) by ring, Int.natAbs_neg,
        ← Int.natCast_sub hij.le, Int.natAbs_natCast]
      omega
    rw [heq]
    apply prod_dvd_factorial_of_inj
    · intro j hj k hk he
      have hj' := hlt j hj
      have hk' := hlt k hk
      change j - i - 1 = k - i - 1 at he
      omega
    · intro j hj
      have hji := hlt j hj
      have hj' := Finset.mem_range.mp (hs (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).2)
      omega
  have hi' := Finset.mem_range.mp (hs hi)
  have hlen : i + (L - 1 - i) = L - 1 := by omega
  exact (mul_dvd_mul hbelow habove).trans (by
    simpa only [hlen] using Nat.factorial_mul_factorial_dvd_factorial_add i (L - 1 - i))

private theorem cast_factorial_multiple_of_interp {f : Polynomial ℤ} {d L : ℕ}
    (hm : f.Monic) (hdeg : f.natDegree = d) (a : ℤ) (s : Finset ℕ)
    (hs : s ⊆ range L) (hc : s.card = d + 1) :
    ∃ c : ℕ → ℤ, ((L - 1).factorial : ℤ) = ∑ i ∈ s, f.eval (a + i) * c i := by
  classical
  let u : ℕ → ℚ := fun i => ((a + (i : ℤ) : ℤ) : ℚ)
  let fq := f.map (Int.castRingHom ℚ)
  have hu : Set.InjOn u s := by
    intro i _ j _ hij
    have he : a + (i : ℤ) = a + (j : ℤ) := Rat.intCast_injective hij
    omega
  have hqmon : fq.Monic := hm.map _
  have hqdeg : fq.natDegree = d := by
    exact (hm.natDegree_map _).trans hdeg
  have hdegree : fq.degree < s.card := by
    rw [degree_eq_natDegree hqmon.ne_zero, hqdeg, hc]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)
  have hlead : (1 : ℚ) = ∑ i ∈ s, fq.eval (u i) /
      ∏ j ∈ s.erase i, (u i - u j) := by
    have htop : fq.coeff d = 1 := hqdeg ▸ hqmon.coeff_natDegree
    rw [← htop]
    conv_lhs => rw [Lagrange.eq_interpolate hu hdegree, Lagrange.interpolate_eq_sum]
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i hi
    have hdi : (∏ j ∈ s.erase i, (X - C (u j))).natDegree = d := by
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem hi, hc, Nat.add_sub_cancel]
    rw [Polynomial.coeff_C_mul, ← hdi, (monic_prod_X_sub_C _ _).coeff_natDegree, mul_one]
  let den : ℕ → ℤ := fun i => ∏ j ∈ s.erase i, ((i : ℤ) - j)
  have hdvd : ∀ i ∈ s, den i ∣ ((L - 1).factorial : ℤ) :=
    fun i hi => int_nodal_dvd_factorial hs hi
  let c : ℕ → ℤ := fun i => if hi : i ∈ s then (hdvd i hi).choose else 0
  have hcdef : ∀ i ∈ s, ((L - 1).factorial : ℤ) = den i * c i := by
    intro i hi
    simpa only [c, dite_eq_left hi] using (hdvd i hi).choose_spec
  have hden : ∀ i ∈ s, (∏ j ∈ s.erase i, (u i - u j)) = (den i : ℚ) := by
    intro i _
    simp only [den, u, Int.cast_prod, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    apply Finset.prod_congr rfl
    intro j _
    ring
  have hdne : ∀ i ∈ s, (∏ j ∈ s.erase i, (u i - u j)) ≠ 0 := by
    intro i hi
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1
        (hu (Finset.mem_erase.mp hj).2 hi he.symm))
  have hcast : (↑((L - 1).factorial : ℤ) : ℚ) =
      ∑ i ∈ s, ((f.eval (a + i) * c i : ℤ) : ℚ) := by
    calc
      _ = (↑((L - 1).factorial : ℤ) : ℚ) * 1 := by rw [mul_one]
      _ = ∑ i ∈ s, (↑((L - 1).factorial : ℤ) : ℚ) *
          (fq.eval (u i) / ∏ j ∈ s.erase i, (u i - u j)) := by rw [hlead, Finset.mul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcdef i hi, Int.cast_mul, ← hden i hi, Int.cast_mul]
        have heval : fq.eval (u i) = ((f.eval (a + (i : ℤ)) : ℤ) : ℚ) := by
          change ((f.map (Int.castRingHom ℚ)).eval (u i)) = _
          rw [Polynomial.eval_map]
          exact Polynomial.eval₂_at_apply _ _
        rw [heval]
        field_simp [hdne i hi]
  exact ⟨c, Rat.intCast_injective (by simpa only [Int.cast_sum] using hcast)⟩

/-- If the modulus does not divide the common factorial denominator, at most \(d\) nodes
in any translated block are good. Distinct positions count even when their residues coincide. -/
theorem consecutive_good_card_le {p t d L : ℕ} {f : Polynomial ℤ}
    (hm : f.Monic) (hdeg : f.natDegree = d) (hL : ¬ (p : ℤ)^t ∣ ((L - 1).factorial : ℤ))
    (a : ℤ) :
    ((range L).filter fun i : ℕ => (p : ℤ)^t ∣ f.eval (a + (i : ℤ))).card ≤ d := by
  classical
  by_contra! h
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (by omega : d + 1 ≤
    ((range L).filter fun i : ℕ => (p : ℤ)^t ∣ f.eval (a + (i : ℤ))).card)
  obtain ⟨c, he⟩ := cast_factorial_multiple_of_interp hm hdeg a s
    (hs.trans (Finset.filter_subset _ _)) hc
  apply hL
  rw [he]
  exact Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (Finset.mem_filter.mp (hs hi)).2 _

/-- The fixed-divisor threshold for a monic integer polynomial of prescribed degree. -/
theorem exists_saturated_iff {p t d : ℕ} (hp : p.Prime) :
    (∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ ∀ x : ℤ, (p : ℤ)^t ∣ f.eval x) ↔
      t ≤ padicValNat p d.factorial := by
  have hbridge : (p : ℤ)^t ∣ (d.factorial : ℤ) ↔ t ≤ padicValNat p d.factorial := by
    norm_cast
    exact padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Nat.factorial_ne_zero d)
  rw [← hbridge]
  constructor
  · rintro ⟨f, hm, hdeg, hall⟩
    by_contra hnot
    have hgood := consecutive_good_card_le hm hdeg
      (L := d + 1) (by simpa using hnot) 0
    have he : ((range (d + 1)).filter fun i : ℕ => (p : ℤ)^t ∣ f.eval (0 + (i : ℤ))) = range (d + 1) :=
      filter_true_of_mem fun i _ => hall (0 + (i : ℤ))
    rw [he, card_range] at hgood
    omega
  · intro hdvd
    refine ⟨descPochhammer ℤ d, monic_descPochhammer ℤ d, descPochhammer_natDegree ℤ d, fun x => ?_⟩
    apply hdvd.trans
    refine ⟨Ring.choose x d, ?_⟩
    rw [Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

private theorem eval_mod_iff (p t : ℕ) (f : Polynomial ℤ) (a : ℤ) :
    (p : ℤ)^t ∣ f.eval a ↔
      (f.map (Int.castRingHom (ZMod (p^t)))).eval (a : ZMod (p^t)) = 0 := by
  rw [Polynomial.eval_map]
  change _ ↔ f.eval₂ (Int.castRingHom (ZMod (p^t))) ((Int.castRingHom (ZMod (p^t))) a) = 0
  rw [Polynomial.eval₂_at_apply]
  change _ ↔ ((f.eval a : ℤ) : ZMod (p^t)) = 0
  simpa only [Nat.cast_pow] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval a) (p^t)).symm

private theorem rootCount_eq_card_ZMod (p t : ℕ) [NeZero (p^t)] (f : Polynomial ℤ) :
    rootCount p t f = ((univ : Finset (ZMod (p^t))).filter
      fun x => (f.map (Int.castRingHom (ZMod (p^t)))).eval x = 0).card := by
  unfold rootCount rootsMod
  apply Finset.card_bij' (fun (a : ℕ) _ => (a : ZMod (p^t))) (fun (x : ZMod (p^t)) _ => x.val)
  · intro a ha
    refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa only [Int.cast_natCast] using (eval_mod_iff p t f (a : ℤ)).mp (mem_filter.mp ha).2
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ?_⟩
    exact (eval_mod_iff p t f (x.val : ℤ)).mpr (by
      simpa using (mem_filter.mp hx).2)
  · intro a ha
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (mem_filter.mp ha).1)
  · intro x _
    exact x.natCast_zmod_val

private theorem rootCount_block (p t d L : ℕ) [NeZero (p^t)] (f : Polynomial ℤ)
    (hm : f.Monic) (hdeg : f.natDegree = d)
    (hL : ¬ (p : ℤ)^t ∣ ((L - 1).factorial : ℤ)) :
    L * rootCount p t f ≤ d * p^t := by
  classical
  let P : ZMod (p^t) → Prop := fun x => (f.map (Int.castRingHom (ZMod (p^t)))).eval x = 0
  let q : ZMod (p^t) → ℕ → ℕ := fun a i => if P (a + (i : ZMod (p^t))) then 1 else 0
  have hq (a : ZMod (p^t)) : ∑ i ∈ range L, q a i ≤ d := by
    have he : ∑ i ∈ range L, q a i =
        ((range L).filter fun i : ℕ => (p : ℤ)^t ∣ f.eval ((a.val : ℤ) + (i : ℤ))).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro i _
      have hi := eval_mod_iff p t f ((a.val : ℤ) + (i : ℤ))
      have hi' : (p : ℤ)^t ∣ f.eval ((a.val : ℤ) + (i : ℤ)) ↔ P (a + (i : ZMod (p^t))) := by
        simpa [P] using hi
      simp only [q, hi']
    rw [he]
    exact consecutive_good_card_le hm hdeg hL (a.val : ℤ)
  have hfix (i : ℕ) : ∑ a : ZMod (p^t), q a i = rootCount p t f := by
    rw [rootCount_eq_card_ZMod, Finset.card_filter]
    exact Fintype.sum_equiv (Equiv.addRight (i : ZMod (p^t))) (fun a => q a i)
      (fun a => if P a then 1 else 0) (fun _ => rfl)
  calc
    L * rootCount p t f = ∑ _i ∈ range L, rootCount p t f := by simp
    _ = ∑ _i ∈ range L, ∑ a : ZMod (p^t), q a _i := by simp_rw [hfix]
    _ = ∑ a : ZMod (p^t), ∑ i ∈ range L, q a i := Finset.sum_comm
    _ ≤ ∑ _a : ZMod (p^t), d := Finset.sum_le_sum fun a _ => hq a
    _ = d * p^t := by simp [ZMod.card, Nat.mul_comm]

/-- The finite average of all translates gives the source's bound on the optimal mass. -/
theorem mass_le_of_block {p t d L : ℕ} (hp : p.Prime) (hL : 0 < L)
    (ht : vpFact p (L - 1) < t) : mass p d t ≤ (d : ℚ) / (L : ℚ) := by
  have hp0 := hp.pos
  have : NeZero (p^t) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨f, hm, hdeg, hf⟩ := maxRoots_attained p d t
  have hfact : ¬ (p : ℤ)^t ∣ ((L - 1).factorial : ℤ) := by
    norm_cast
    rw [padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Nat.factorial_ne_zero _)]
    exact not_le.mpr ht
  have hcount := rootCount_block p t d L f hm hdeg hfact
  rw [hf] at hcount
  have hqL : (0 : ℚ) < L := by exact_mod_cast hL
  have hqp : 0 < (p : ℚ)^t := by positivity
  rw [mass, div_le_div_iff₀ hqp hqL, mul_comm (maxRoots p d t : ℚ)]
  exact_mod_cast hcount

/-- The optimal mass is one exactly at the factorial saturation threshold. -/
theorem mass_eq_one_iff {p d t : ℕ} (hp : p.Prime) : mass p d t = 1 ↔ t ≤ vpFact p d := by
  have hp0 := hp.pos
  have : NeZero (p^t) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hqp : (p : ℚ)^t ≠ 0 := by positivity
  have hcount : mass p d t = 1 ↔ maxRoots p d t = p^t := by
    rw [mass, div_eq_iff hqp]
    norm_cast
    simp
  rw [hcount, vpFact, ← exists_saturated_iff hp (t := t) (d := d)]
  constructor
  · intro hs
    obtain ⟨f, hm, hdeg, hf⟩ := maxRoots_attained p d t
    refine ⟨f, hm, hdeg, fun a => (eval_mod_iff p t f a).mpr ?_⟩
    rw [hs, rootCount_eq_card_ZMod] at hf
    have he := (Finset.card_eq_iff_eq_univ _).mp (hf.trans (ZMod.card _).symm)
    have ha : (a : ZMod (p^t)) ∈ (univ : Finset (ZMod (p^t))).filter
        (fun x => (f.map (Int.castRingHom (ZMod (p^t)))).eval x = 0) :=
      he.symm ▸ mem_univ (a : ZMod (p^t))
    exact (mem_filter.mp ha).2
  · rintro ⟨f, hm, hdeg, hall⟩
    have hf : rootCount p t f = p^t := by
      unfold rootCount rootsMod
      rw [filter_true_of_mem fun (x : ℕ) _ => hall (x : ℤ), card_range]
    apply le_antisymm
    · obtain ⟨g, _, _, hg⟩ := maxRoots_attained p d t
      exact hg ▸ rootCount_le p t g
    · exact hf ▸ rootCount_le_maxRoots p d t f hm hdeg

#print axioms consecutive_good_card_le
#print axioms exists_saturated_iff
#print axioms mass_le_of_block
#print axioms mass_eq_one_iff

end KiwiLean.AuditA3
