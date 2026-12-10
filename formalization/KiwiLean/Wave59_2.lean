import KiwiLean.Wave59_2Core

namespace KiwiLean.Wave59_2
open scoped BigOperators

def coeffZ (t d : ℕ) (k : ℤ) : ℚ := if k < 0 then 0 else nestedCoeff t d k.toNat

theorem coeffZ_nonneg (t d : ℕ) (k : ℤ) : 0 ≤ coeffZ t d k := by
  unfold coeffZ
  split
  · exact le_rfl
  · exact nestedCoeff_nonneg _ _ _

private theorem coeffZ_one (t : ℕ) (k : ℤ) : coeffZ t 1 k = if k = t then 1 else 0 := by
  have hn : nestedCoeff t 1 = fun j => if j=t then 1 else 0 := by
    apply chooseEval_injective
    funext j
    rw [nestedCoeff_evaluates, Nat.choose_one_right]
    unfold chooseEval
    by_cases h : t ≤ j
    · rw [Finset.sum_eq_single t]
      · simp
      · intro i _ hi
        simp [hi]
      · simp [h]
    · rw [Nat.choose_eq_zero_of_lt (by omega : j < t), Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hit : i ≠ t := by omega
      simp [hit]
  by_cases hk : k < 0
  · have hkt : k ≠ (t:ℤ) := by omega
    simp [coeffZ,hk,hkt]
  · have ht : k.toNat = t ↔ k = (t:ℤ) := by omega
    simp [coeffZ,hk,hn,ht]

private theorem coeffZ_one_lc (t : ℕ) : LogConcave (coeffZ t 1) := by
  refine ⟨coeffZ_nonneg _ _, ?_, ?_⟩
  · intro i j k hij hjk hi hk
    simp only [coeffZ_one] at *
    have ei : i = (t:ℤ) := by
      by_contra h
      simp [h] at hi
    have ek : k = (t:ℤ) := by
      by_contra h
      simp [h] at hk
    have ej : j = (t:ℤ) := by omega
    simp [ej]
  · intro i
    simp only [coeffZ_one]
    by_cases h : i-1 = (t:ℤ)
    · have hp : i+1 ≠ (t:ℤ) := by omega
      simp [hp,apply_ite]
    · simp [h, apply_ite]

private theorem available_of_pos {t d : ℕ} {k : ℤ} (h : 0 < coeffZ t d k) :
    0 ≤ k ∧ d ≤ k.toNat.choose t := by
  have hk : ¬ k < 0 := by
    intro hn
    simp [coeffZ,hn] at h
  exact ⟨le_of_not_gt hk,
    positive_nestedCoeff_uses_available_edges (nestedCoeff_nonneg t d) (by simpa [coeffZ,hk] using h)⟩

private theorem diag_mul (t d : ℕ) (k : ℤ) :
    chooseCol t k * (coeffZ t d k * diagCoeff t d k)
      = (chooseCol t k - d) * coeffZ t d k := by
  by_cases h : 0 < coeffZ t d k
  · have av := available_of_pos h
    have hd : (d:ℚ) ≤ chooseCol t k := by
      simp [chooseCol,not_lt.mpr av.1]
      exact_mod_cast av.2
    by_cases hc : 0 < chooseCol t k
    · rw [diagCoeff_eq hd hc]
      field_simp
    · have hz := le_antisymm (le_of_not_gt hc) ((chooseCol_lc t).nonneg k)
      have hd0 : (d:ℚ) = 0 := le_antisymm (hz ▸ hd) (by positivity)
      simp [hz,hd0]
  · have hz := le_antisymm (le_of_not_gt h) (coeffZ_nonneg t d k)
    simp [hz]

def nextInner (t d : ℕ) (k : ℤ) : ℚ :=
  convolution (coeffZ t d) (patch (chooseRow t) (diagCoeff t d k)) t k

theorem coeffZ_step (t d : ℕ) (k : ℤ) :
    coeffZ t (d+1) k = chooseCol t k * nextInner t d k / ((d:ℚ)+1) := by
  by_cases hk : k < 0
  · simp [coeffZ,chooseCol,hk]
  · have hk' : 0 ≤ k := le_of_not_gt hk
    have hsum (s : ℕ) :
        (if s ≤ k.toNat then nestedCoeff t d (k.toNat-s) else 0) = coeffZ t d (k-s) := by
      by_cases h : s ≤ k.toNat
      · have hz : ¬ k - (s:ℤ) < 0 := by omega
        have hn : (k-(s:ℤ)).toNat = k.toNat-s := by omega
        simp [h,coeffZ,hz,hn]
      · have hz : k - (s:ℤ) < 0 := by omega
        simp [h,coeffZ,hz]
    have hn (s : ℕ) : chooseRow t (s:ℤ) = (t.choose s:ℚ) := by simp [chooseRow]
    have hc : chooseCol t k = (k.toNat.choose t:ℚ) := by simp [chooseCol,hk]
    have hu : coeffZ t d k = nestedCoeff t d k.toNat := ite_eq_right hk
    rw [show coeffZ t (d+1) k = nestedCoeff t (d+1) k.toNat from ite_eq_right hk, nestedCoeff,addEdge]
    simp_rw [hsum, ← hn, ← hc]
    unfold nextInner convolution
    congr 1
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [Nat.cast_zero,sub_zero,patch,ite_true]
    have hp (s : ℕ) : ((s+1:ℕ):ℤ) ≠ 0 := by omega
    simp_rw [hp,ite_false,mul_comm (chooseRow t _)]
    have hr : chooseRow t 0 = 1 := by simp [chooseRow]
    rw [hr, mul_one, ← hu]
    simp only [mul_add]
    rw [diag_mul]
    ring

#print axioms coeffZ_step

private theorem next_weight_nonneg (t d : ℕ) (k s : ℤ) :
    0 ≤ patch (chooseRow t) (diagCoeff t d k) s := by
  by_cases h : s=0
  · subst s
    simpa [patch] using (diagCoeff_bounds t d k).1
  · simpa [patch,h] using (chooseRow_lc t).nonneg s

private theorem nextInner_nonneg (t d : ℕ) (k : ℤ) : 0 ≤ nextInner t d k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (coeffZ_nonneg _ _ _) (next_weight_nonneg _ _ _ _)

private theorem nextInner_pos_source {t d : ℕ} {k : ℤ} (h : 0 < nextInner t d k) :
    ∃ s : ℕ, s ≤ t ∧ 0 < coeffZ t d (k-s) := by
  unfold nextInner convolution at h
  obtain ⟨s,hs,hsp⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun (s : ℕ) _ => mul_nonneg (coeffZ_nonneg t d (k-s)) (next_weight_nonneg t d k s))).mp h
  have ha : 0 < coeffZ t d (k-s) := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hh (next_weight_nonneg _ _ _ _))) hsp
  exact ⟨s,by simpa using Finset.mem_range.mp hs,ha⟩

private theorem nextInner_pos_of_shift {t d : ℕ} {k : ℤ} {s : ℕ}
    (hs : 1 ≤ s) (hst : s ≤ t) (ha : 0 < coeffZ t d (k-s)) :
    0 < nextInner t d k := by
  have hz : (s:ℤ) ≠ 0 := by omega
  have hp : 0 < chooseRow t s := chooseRow_pos.mpr (by omega)
  apply lt_of_lt_of_le (b := coeffZ t d (k-s) * patch (chooseRow t) (diagCoeff t d k) s)
  · simpa only [patch, hz, ite_false] using mul_pos ha hp
  · exact Finset.single_le_sum
      (f := fun u : ℕ => coeffZ t d (k-u) * patch (chooseRow t) (diagCoeff t d k) u)
      (fun u _ => mul_nonneg (coeffZ_nonneg _ _ _) (next_weight_nonneg _ _ _ _))
      (Finset.mem_range.mpr (by omega))

private theorem nextInner_convex_support {t d : ℕ} (ht : 1 ≤ t)
    (h : LogConcave (coeffZ t d)) :
    ∀ i j k, i ≤ j → j ≤ k → 0 < nextInner t d i → 0 < nextInner t d k →
      0 < nextInner t d j := by
  intro i j k hij hjk hi hk
  by_cases hji : j = i
  · simpa [hji] using hi
  by_cases hjk' : j = k
  · simpa [hjk'] using hk
  obtain ⟨u,hu,hip⟩ := nextInner_pos_source hi
  obtain ⟨v,hv,hkp⟩ := nextInner_pos_source hk
  let A := i - (u:ℤ)
  let B := k - (v:ℤ)
  let x := max (min A B) (j-(t:ℤ))
  have ha : min A B ≤ j-1 := (min_le_left A B).trans (by dsimp [A]; omega)
  have hb : j-(t:ℤ) ≤ max A B := (show j-(t:ℤ) ≤ B by dsimp [B]; omega).trans
    (le_max_right A B)
  have hxa : min A B ≤ x := le_max_left _ _
  have hxb : x ≤ max A B := max_le (min_le_max) hb
  have hxj : x ≤ j-1 := max_le ha (by omega)
  have hxt : j-(t:ℤ) ≤ x := le_max_right _ _
  have hp : 0 < coeffZ t d x := by
    by_cases hab : A ≤ B
    · rw [min_eq_left hab] at hxa
      rw [max_eq_right hab] at hxb
      exact h.convex_support A x B hxa hxb hip hkp
    · have hba := le_of_not_ge hab
      rw [min_eq_right hba] at hxa
      rw [max_eq_left hba] at hxb
      exact h.convex_support B x A hxa hxb hkp hip
  let s := (j-x).toNat
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hst : s ≤ t := by dsimp [s]; omega
  have hjs : j-(s:ℤ) = x := by dsimp [s]; omega
  exact nextInner_pos_of_shift hs hst (hjs.symm ▸ hp)

private theorem nextInner_lc {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d)
    (ha : LogConcave (coeffZ t d)) : LogConcave (nextInner t d) := by
  refine ⟨nextInner_nonneg _ _, nextInner_convex_support ht ha, ?_⟩
  intro k
  by_cases hn : ∃ m : ℕ, 0 < nestedCoeff t d m
  · let m := Nat.find hn
    have hm : 0 < nestedCoeff t d m := Nat.find_spec hn
    have hcap : d ≤ m.choose t := positive_nestedCoeff_uses_available_edges (nestedCoeff_nonneg t d) hm
    have hmt : t ≤ m := by
      by_contra! h
      rw [Nat.choose_eq_zero_of_lt h] at hcap
      omega
    have hL : ∀ i < (m:ℤ), coeffZ t d i = 0 := by
      intro i hi
      by_cases hneg : i < 0
      · simp [coeffZ,hneg]
      · simp only [coeffZ,hneg,ite_false]
        apply le_antisymm _ (nestedCoeff_nonneg _ _ _)
        apply le_of_not_gt
        intro hp
        have hf : m ≤ i.toNat := Nat.find_min' hn hp
        omega
    have hAvail : (d:ℚ) ≤ chooseCol t (m:ℤ) := by
      simpa [chooseCol, show ¬(m:ℤ) < 0 by omega] using (show (d:ℚ) ≤ (m.choose t:ℚ) by exact_mod_cast hcap)
    have hmt' : (t:ℤ) ≤ (m:ℤ) := by omega
    have hb0 : chooseRow t 0 = 1 := by simp [chooseRow]
    have hn0 (i : ℤ) (hi : i < 0) : chooseRow t i = 0 := by simp [chooseRow,hi]
    have hp0 : chooseRow t ((t:ℤ)+1) = 0 := by
      have hh := not_lt_of_ge (show (0:ℤ) ≤ (t:ℤ)+1 by omega)
      have ee : ((t:ℤ)+1).toNat = t+1 := by omega
      simp [chooseRow,hh,ee]
    simpa only [nextInner,pow_two] using
      variable_convolution_adjacent ha (chooseRow_lc t) hb0 hn0 t hp0
        (diagCoeff t d) (m:ℤ) hL (diagCoeff_bounds t d)
        (diagCoeff_mono_on hmt' hAvail) (diagCoeff_concave_on hmt' hAvail) k
  · have hz (i : ℤ) : coeffZ t d i = 0 := by
      unfold coeffZ
      split
      · rfl
      · exact le_antisymm (le_of_not_gt fun h => hn ⟨_,h⟩) (nestedCoeff_nonneg _ _ _)
    simp [nextInner,convolution,hz]

private theorem lc_mul_div {a b : ℤ → ℚ} (ha : LogConcave a) (hb : LogConcave b)
    {c : ℚ} (hc : 0 < c) : LogConcave (fun k => a k*b k/c) := by
  refine ⟨fun k => div_nonneg (mul_nonneg (ha.nonneg k) (hb.nonneg k)) hc.le,?_,?_⟩
  · intro i j k hij hjk hi hk
    have hp (s : ℤ) (hs : 0 < a s*b s/c) : 0 < a s ∧ 0 < b s := by
      have h := (lt_div_iff₀ hc).mp hs
      simp only [zero_mul] at h
      constructor
      · exact lt_of_le_of_ne (ha.nonneg s) (by intro he; simp [← he] at h)
      · exact lt_of_le_of_ne (hb.nonneg s) (by intro he; simp [← he] at h)
    exact div_pos (mul_pos (ha.convex_support _ _ _ hij hjk (hp i hi).1 (hp k hk).1)
      (hb.convex_support _ _ _ hij hjk (hp i hi).2 (hp k hk).2)) hc
  · intro k
    simp only [div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (mul_nonneg hc.le hc.le)
    rw [mul_mul_mul_comm, mul_mul_mul_comm (a k)]
    exact mul_le_mul (ha.adjacent k) (hb.adjacent k)
      (mul_nonneg (hb.nonneg _) (hb.nonneg _)) (mul_nonneg (ha.nonneg _) (ha.nonneg _))

/-- The binomial-basis coefficients of nested binomials are log-concave, with
no internal zeros, for every positive edge size and edge count. -/
theorem nestedCoeff_logConcave {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) :
    LogConcave (coeffZ t d) := by
  induction d, hd using Nat.le_induction with
  | base => exact coeffZ_one_lc t
  | succ d hd ih =>
    rw [show coeffZ t (d+1) = fun k => chooseCol t k * nextInner t d k / ((d:ℚ)+1)
      from funext (coeffZ_step t d)]
    exact lc_mul_div (chooseCol_lc t) (nextInner_lc ht hd ih) (by positivity)

#print axioms nestedCoeff_logConcave

private theorem atLeastSize_of_pos {t d : ℕ} (hd : 1 ≤ d) {k : ℤ}
    (h : 0 < coeffZ t d k) : (t:ℤ) ≤ k := by
  obtain ⟨hk, hcap⟩ := available_of_pos h
  by_contra! hbad
  have hh : k.toNat < t := by omega
  rw [Nat.choose_eq_zero_of_lt hh] at hcap
  omega

private theorem nextInner_atLeastSize {t d : ℕ} (hd : 1 ≤ d) {k : ℤ}
    (h : 0 < nextInner t d k) : (t:ℤ) ≤ k := by
  obtain ⟨s, _, hs⟩ := nextInner_pos_source h
  have hh := atLeastSize_of_pos hd hs
  omega

private theorem pos_coeffZ_step {t d : ℕ} {k : ℤ}
    (hk : (t:ℤ) ≤ k) (h : 0 < nextInner t d k) : 0 < coeffZ t (d+1) k := by
  rw [coeffZ_step]
  exact div_pos (mul_pos (chooseCol_pos.mpr hk) h) (by positivity)

private theorem nextInner_pos_of_diagonal {t d : ℕ} {k : ℤ}
    (ha : 0 < coeffZ t d k) (hc : (d:ℚ) < chooseCol t k) : 0 < nextInner t d k := by
  have hβ : 0 < diagCoeff t d k := by
    have hc' : 0 < chooseCol t k := lt_of_le_of_lt (by positivity) hc
    rw [diagCoeff_eq hc.le hc']
    exact sub_pos.mpr ((div_lt_iff₀ hc').mpr (by simpa using hc))
  apply lt_of_lt_of_le (b := coeffZ t d k * diagCoeff t d k) (mul_pos ha hβ)
  have he := Finset.single_le_sum
    (f := fun s : ℕ => coeffZ t d (k-s) * patch (chooseRow t) (diagCoeff t d k) s)
    (fun s _ => mul_nonneg (coeffZ_nonneg _ _ _) (next_weight_nonneg _ _ _ _))
    (show 0 ∈ Finset.range (t+1) by simp)
  simpa [patch, nextInner, convolution] using he

private theorem coeffZ_top_pos {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) :
    0 < coeffZ t d ((t*d : ℕ):ℤ) := by
  induction d, hd using Nat.le_induction with
  | base => simp [coeffZ_one]
  | succ d hd ih =>
    have htk : (t:ℤ) ≤ ((t*(d+1):ℕ):ℤ) := by
      exact_mod_cast (show t ≤ t*(d+1) by rw [Nat.mul_succ]; omega)
    apply pos_coeffZ_step htk
    apply nextInner_pos_of_shift ht le_rfl
    simpa [Nat.mul_succ] using ih

theorem coeffZ_support {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) (k : ℤ) :
    0 < coeffZ t d k ↔ (t:ℤ) ≤ k ∧ d ≤ k.toNat.choose t ∧ k ≤ ((t*d:ℕ):ℤ) := by
  induction d, hd using Nat.le_induction generalizing k with
  | base =>
    simp only [coeffZ_one, Nat.mul_one]
    constructor
    · split
      · intro _
        rename_i e
        subst k
        simp
      · exact fun h => False.elim ((lt_irrefl _) h)
    · rintro ⟨h,_,h'⟩
      simp [le_antisymm h' h]
  | succ d hd ih =>
    constructor
    · intro hp
      have ha := available_of_pos hp
      have hk := atLeastSize_of_pos (by omega : 1 ≤ d+1) hp
      refine ⟨hk,ha.2,?_⟩
      have hn : 0 < nextInner t d k := by
        by_contra! hn
        rw [coeffZ_step] at hp
        exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos ((chooseCol_lc t).nonneg _) hn) (by positivity))) hp
      obtain ⟨s,hs,hsp⟩ := nextInner_pos_source hn
      have hk' := ((ih _).mp hsp).2.2
      rw [Nat.mul_succ, Nat.cast_add]
      omega
    · rintro ⟨hk,hc,hu⟩
      apply pos_coeffZ_step hk
      by_cases h : k ≤ ((t*d:ℕ):ℤ)
      · have hp := (ih _).mpr ⟨hk, by omega,h⟩
        apply nextInner_pos_of_diagonal hp
        have hnn : ¬ k < 0 := by omega
        simp [chooseCol, hnn]
        omega
      · let s := (k-((t*d:ℕ):ℤ)).toNat
        have hs : 1 ≤ s := by dsimp [s]; omega
        have hst : s ≤ t := by
          rw [Nat.mul_succ, Nat.cast_add] at hu
          dsimp [s]
          omega
        have he : k-(s:ℤ) = ((t*d:ℕ):ℤ) := by dsimp [s]; omega
        exact nextInner_pos_of_shift hs hst (he.symm ▸ coeffZ_top_pos ht hd)

theorem normalizedCoeff_logConcave {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) :
    LogConcave (fun k => coeffZ t d k / chooseCol t k) := by
  cases d with
  | zero => omega
  | succ d =>
    by_cases h : d=0
    · subst d
      have he (k : ℤ) : coeffZ t 1 k / chooseCol t k = coeffZ t 1 k := by
        by_cases hk : k = (t:ℤ)
        · subst k
          have hnn : ¬(t:ℤ) < 0 := by omega
          simp [chooseCol,hnn]
        · simp [coeffZ_one,hk]
      simp_rw [he]
      exact coeffZ_one_lc t
    · have hpos : 1 ≤ d := by omega
      have he (k : ℤ) : coeffZ t (d+1) k / chooseCol t k = nextInner t d k / ((d:ℚ)+1) := by
        by_cases hk : (t:ℤ) ≤ k
        · rw [coeffZ_step]
          have hn := (chooseCol_pos.mpr hk).ne'
          have hd' : ((d:ℚ)+1) ≠ 0 := by positivity
          field_simp
        · have hz : nextInner t d k = 0 := by
            exact le_antisymm (le_of_not_gt fun h => hk (nextInner_atLeastSize hpos h))
              (nextInner_nonneg _ _ _)
          simp [coeffZ_step,hz]
      simp_rw [he]
      have hOne : LogConcave (fun _ => (1:ℚ)) := ⟨fun _ => by norm_num,
        fun _ _ _ _ _ _ _ => by norm_num, fun _ => le_rfl⟩
      simpa only [one_mul] using
        lc_mul_div hOne (nextInner_lc ht hpos (nestedCoeff_logConcave ht hpos)) (by positivity : 0 < (d:ℚ)+1)

#print axioms coeffZ_support
#print axioms normalizedCoeff_logConcave

private theorem chooseCol_strict_at {t : ℕ} (ht : 1 ≤ t) (k : ℤ)
    (hk : (t:ℤ) ≤ k-1) :
    chooseCol t (k-1) * chooseCol t (k+1) < (chooseCol t k)^2 := by
  let j := (k-1).toNat
  have hj : t ≤ j := by dsimp [j]; omega
  have eu : (j:ℤ) = k-1 := by dsimp [j]; omega
  have ek : ((j+1:ℕ):ℤ) = k := by omega
  have ev : ((j+2:ℕ):ℤ) = k+1 := by omega
  rw [← eu, ← ev, ← ek]
  have hcast (m : ℕ) : chooseCol t (m:ℤ) = (m.choose t:ℚ) := by
    simp [chooseCol, show ¬(m:ℤ) < 0 by omega]
  simp only [hcast]
  have hmul (m : ℕ) (hm : t ≤ m+1) :
      (m.choose t:ℚ)*((m:ℚ)+1) = ((m+1).choose t:ℚ)*((m:ℚ)+1-t) := by
    have e : ((m.choose t*(m+1) : ℕ) : ℚ) = (((m+1).choose t*(m+1-t) : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_mul_succ_eq m t
    push_cast [Nat.cast_sub hm] at e
    exact e
  have h1 := hmul j (by omega)
  have h2 := hmul (j+1) (by omega)
  push_cast at h2
  have hj' : (t:ℚ) ≤ j := by exact_mod_cast hj
  have ht' : 0 < (t:ℚ) := by exact_mod_cast ht
  have hpos : 0 < ((j:ℚ)+1)*((j:ℚ)+1+1-t) := mul_pos (by positivity) (by linarith)
  apply lt_of_mul_lt_mul_right _ hpos.le
  calc
    _ = ((j.choose t:ℚ)*((j:ℚ)+1))*(((j+2).choose t:ℚ)*((j:ℚ)+1+1-t)) := by ring
    _ = ((j+1).choose t:ℚ)^2*(((j:ℚ)+1-t)*((j:ℚ)+1+1)) := by rw [h1,← h2]; ring
    _ < _ := by
      have hh : 0 < ((j+1).choose t:ℚ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ j+1)
      apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos hh)
      nlinarith only [ht']

theorem coeffZ_strict_at {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) (k : ℤ)
    (hleft : 0 < coeffZ t d (k-1)) (hright : 0 < coeffZ t d (k+1)) :
    coeffZ t d (k-1)*coeffZ t d (k+1) < (coeffZ t d k)^2 := by
  let a := coeffZ t d
  let b := chooseCol t
  let c (s : ℤ) := a s / b s
  change a (k-1)*a (k+1) < (a k)^2
  have hm := atLeastSize_of_pos hd hleft
  have hb (s : ℤ) (hs : k-1 ≤ s) : 0 < b s := chooseCol_pos.mpr (hm.trans hs)
  have he (s : ℤ) (hs : k-1 ≤ s) : a s = b s * c s := by
    dsimp [c]
    have hn := (hb s hs).ne'
    field_simp
  have hc : LogConcave c := normalizedCoeff_logConcave ht hd
  have hp : 0 < c k := by
    exact div_pos ((nestedCoeff_logConcave ht hd).convex_support _ _ _
      (by omega) (by omega) hleft hright) (hb _ (by omega))
  rw [he (k-1) le_rfl, he (k+1) (by omega), he k (by omega), mul_pow]
  calc
    _ = (b (k-1)*b (k+1))*(c (k-1)*c (k+1)) := by ring
    _ ≤ (b (k-1)*b (k+1))*(c k)^2 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hb _ le_rfl).le (hb _ (by omega)).le)
      simpa only [pow_two] using hc.adjacent k
    _ < _ := mul_lt_mul_of_pos_right (chooseCol_strict_at ht k hm) (sq_pos_of_pos hp)

/-- The finite evaluation identity uniquely identifies the generally
zero-extended coefficient sequence proved log-concave above. -/
theorem nested_binomial_coefficients (t d : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ d) :
    (∀ n, ∑ k ∈ Finset.range (n+1), (n.choose k:ℚ)*nestedCoeff t d k
      = ((n.choose t).choose d:ℚ)) ∧ LogConcave (coeffZ t d) :=
  ⟨nestedCoeff_evaluates t d, nestedCoeff_logConcave ht hd⟩

#print axioms coeffZ_strict_at
#print axioms nested_binomial_coefficients
end KiwiLean.Wave59_2
