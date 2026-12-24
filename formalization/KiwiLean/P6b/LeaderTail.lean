import Mathlib

/-! Exact finite exposure bounds for the leader-clique trials of P6b §2. -/
namespace KiwiLean.P6b.Tail
open Finset
open scoped Classical
noncomputable section

/-- Each failure and each legal replacement gives a distinct pair consisting
of a prior sample and a replacement producing failure. -/
theorem count_swaps {Ω R : Type} (S : Finset Ω) (U : Finset R)
    (P : Ω → Prop) [DecidablePred P] (flip : R → Ω → Ω)
    (hi : ∀ u, Function.Involutive (flip u))
    (hs : ∀ u ∈ U, ∀ σ ∈ S, flip u σ ∈ S)
    {Δ : ℕ} (few : ∀ σ ∈ S, (U.filter (fun u ↦ P (flip u σ))).card ≤ Δ) :
    (S.filter P).card * U.card ≤ S.card * Δ := by
  let f : (Σ _ : Ω, R) → (Σ _ : Ω, R) := fun p ↦ ⟨flip p.2 p.1,p.2⟩
  have hf : Function.Involutive f := by
    rintro ⟨σ,u⟩
    change (⟨flip u (flip u σ),u⟩ : Σ _ : Ω, R) = ⟨σ,u⟩
    rw [hi u σ]
  calc
    _ = ((S.filter P).sigma (fun _ ↦ U)).card := by
      rw [card_sigma, sum_const, smul_eq_mul]
    _ ≤ (S.sigma (fun σ ↦ U.filter (fun u ↦ P (flip u σ)))).card := by
      refine Finset.card_le_card_of_injOn f ?_ hf.injective.injOn
      rintro ⟨σ,u⟩ h
      obtain ⟨hσ,hu⟩ := Finset.mem_sigma.mp h
      obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hσ
      refine Finset.mem_sigma.mpr ⟨hs u hu σ hm, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
      change P (flip u (flip u σ))
      rwa [hi u σ]
    _ ≤ _ := by
      rw [card_sigma]
      simpa only [sum_const, smul_eq_mul] using Finset.sum_le_sum few

variable {I V : Type} [Fintype I] [DecidableEq I]
abbrev Sample (m : I → ℕ) := ∀ i, Equiv.Perm (Fin (m i))

theorem sample_card (m : I → ℕ) :
    Fintype.card (Sample m) = ∏ i, (m i).factorial := by
  simp only [Sample, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]

variable {m : I → ℕ}

def Extends (G : SimpleGraph V) (slot : ∀ i, Fin (m i) → V)
    (σ : Sample m) (t : ℕ) : Prop :=
  ∀ ℓ : I, ∃ p : (∀ i, Fin (m i)), (p ℓ).val = 0 ∧ (∀ i, (p i).val ≤ t) ∧
    G.IsClique (Set.range fun i ↦ slot i (σ i (p i)))

/-- A per-target-part bound suffices. A bound on the total missing
cross degree implies this for every other part. -/
def Missing (G : SimpleGraph V) (slot : ∀ i, Fin (m i) → V) (Δ : ℕ) : Prop :=
  ∀ a b, a ≠ b → ∀ x : Fin (m a),
    (univ.filter fun y : Fin (m b) ↦ ¬G.Adj (slot a x) (slot b y)).card ≤ Δ

private def flipAt (b : I) (j s : Fin (m b)) (σ : Sample m) : Sample m :=
  Function.update σ b ((Equiv.swap j s).trans (σ b))

omit [Fintype I] in
private theorem flip_inv (b : I) (j s : Fin (m b)) :
    Function.Involutive (flipAt b j s) := by
  intro σ
  funext a
  by_cases ha : a = b
  · subst a
    apply Equiv.ext
    intro x
    simp only [flipAt, Function.update_self, Equiv.trans_apply, Equiv.swap_apply_self]
  · simp only [flipAt, Function.update_of_ne ha]

def trial (slot : ∀ i, Fin (m i) → V) (q : ℕ → ∀ i, Fin (m i))
    (j : ℕ) (σ : Sample m) (i : I) : V := slot i (σ i (q j i))

def failures (G : SimpleGraph V) (slot : ∀ i, Fin (m i) → V)
    (q : ℕ → ∀ i, Fin (m i)) (j : ℕ) : Finset (Sample m) :=
  univ.filter (fun σ ↦ ∀ u < j, ¬G.IsClique (Set.range (trial slot q u σ)))

variable {G : SimpleGraph V} {slot : ∀ i, Fin (m i) → V}
  {Δ J L : ℕ} {ℓ : I} {q : ℕ → ∀ i, Fin (m i)}

/-- A swap in part b at or beyond the next exposure preserves all prior failures. -/
private theorem failures_flip
    (seq : ∀ j < J, ∀ b, b ≠ ℓ → (q j b).val = j)
    {j : ℕ} (hj : j < J) {b : I} (hb : b ≠ ℓ) {s : Fin (m b)}
    (hs : s ∈ Ici (q j b)) {σ : Sample m} (hσ : σ ∈ failures G slot q j) :
    flipAt b (q j b) s σ ∈ failures G slot q j := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro u hu
  have hlt : q u b < q j b := by
    rw [Fin.lt_def, seq u (hu.trans hj) b hb, seq j hj b hb]
    exact hu
  have he : trial slot q u (flipAt b (q j b) s σ) = trial slot q u σ := by
    funext a
    by_cases ha : a = b
    · subst a
      simp only [trial, flipAt, Function.update_self, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne hlt.ne (hlt.trans_le (mem_Ici.mp hs)).ne]
    · simp only [trial, flipAt, Function.update_of_ne ha]
  rw [he]
  exact (mem_filter.mp hσ).2 u hu

private theorem pair_count (miss : Missing G slot Δ) (size : ∀ i, J + L ≤ m i)
    (seq : ∀ j < J, ∀ b, b ≠ ℓ → (q j b).val = j)
    {j : ℕ} (hj : j < J) {a b : I} (hab : a ≠ b) (hb : b ≠ ℓ) :
    ((failures G slot q j).filter (fun σ ↦
      ¬G.Adj (trial slot q j σ a) (trial slot q j σ b))).card * L ≤
      (failures G slot q j).card * Δ := by
  have hL : L ≤ (Ici (q j b)).card := by
    rw [Fin.card_Ici, seq j hj b hb]
    have := size b
    omega
  refine (Nat.mul_le_mul_left _ hL).trans ?_
  apply count_swaps _ _ _ (flipAt b (q j b)) (flip_inv b (q j b))
    (fun _ hs _ hσ ↦ failures_flip seq hj hb hs hσ)
  intro σ _
  refine le_trans ?_ (miss a b hab (σ a (q j a)))
  refine Finset.card_le_card_of_injOn (σ b) ?_ (σ b).injective.injOn
  intro u hu
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have H := (mem_filter.mp hu).2
  simpa only [trial, flipAt, Function.update_of_ne hab, Function.update_self,
    Equiv.trans_apply, Equiv.swap_apply_left] using H

private theorem trial_step (miss : Missing G slot Δ) (size : ∀ i, J + L ≤ m i)
    (seq : ∀ j < J, ∀ b, b ≠ ℓ → (q j b).val = j) {j : ℕ} (hj : j < J) :
    (failures G slot q (j+1)).card * L ≤
      (failures G slot q j).card * ((Fintype.card I)^2 * Δ) := by
  let pairs : Finset (I × I) := univ.filter (fun p ↦ p.1 ≠ p.2 ∧ p.2 ≠ ℓ)
  let bad (p : I × I) := (failures G slot q j).filter
    (fun σ ↦ ¬G.Adj (trial slot q j σ p.1) (trial slot q j σ p.2))
  have sub : failures G slot q (j+1) ⊆ pairs.biUnion bad := by
    intro σ hσ
    have H := (mem_filter.mp hσ).2
    have hprev : σ ∈ failures G slot q j :=
      mem_filter.mpr ⟨mem_univ _, fun u hu ↦ H u (by omega)⟩
    by_contra hn
    apply H j (by omega)
    intro x hx y hy hxy
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    have hab : a ≠ b := fun he ↦ hxy (congrArg (trial slot q j σ) he)
    by_contra hbad
    by_cases hb : b = ℓ
    · have ha : a ≠ ℓ := fun he ↦ hab (he.trans hb.symm)
      exact hn (mem_biUnion.mpr ⟨(b,a), mem_filter.mpr ⟨mem_univ _,hab.symm,ha⟩,
        mem_filter.mpr ⟨hprev,fun e ↦ hbad e.symm⟩⟩)
    · exact hn (mem_biUnion.mpr ⟨(a,b), mem_filter.mpr ⟨mem_univ _,hab,hb⟩,
        mem_filter.mpr ⟨hprev,hbad⟩⟩)
  have hc : pairs.card ≤ (Fintype.card I)^2 := by
    simpa only [Fintype.card_prod, sq] using card_le_univ pairs
  calc
    _ ≤ (∑ p ∈ pairs, (bad p).card) * L :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ p ∈ pairs, (bad p).card * L := Finset.sum_mul _ _ _
    _ ≤ ∑ _p ∈ pairs, (failures G slot q j).card * Δ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hab,hb⟩ := (mem_filter.mp hp).2
      exact pair_count miss size seq hj hab hb
    _ = pairs.card * ((failures G slot q j).card * Δ) := by rw [sum_const, smul_eq_mul]
    _ ≤ (Fintype.card I)^2 * ((failures G slot q j).card * Δ) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

/-- No independence assumption on trial outcomes. Only the ambient product
of uniform index permutations is counted. -/
theorem leader_tail (miss : Missing G slot Δ) (size : ∀ i, J + L ≤ m i)
    (seq : ∀ j < J, ∀ b, b ≠ ℓ → (q j b).val = j)
    (t : ℕ) (ht : t ≤ J) :
    (failures G slot q t).card * L ^ t ≤
      Fintype.card (Sample m) * ((Fintype.card I)^2 * Δ) ^ t := by
  induction t with
  | zero => simp [failures]
  | succ j ih =>
    let A := (Fintype.card I)^2 * Δ
    calc
      _ = ((failures G slot q (j+1)).card * L) * L ^ j := by rw [pow_succ]; ring
      _ ≤ ((failures G slot q j).card * A) * L ^ j :=
        Nat.mul_le_mul_right _ (trial_step miss size seq ht)
      _ = ((failures G slot q j).card * L ^ j) * A := by ring
      _ ≤ (Fintype.card (Sample m) * A ^ j) * A := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by rw [pow_succ, mul_assoc]

/-- The j-th trial fixes rank zero at the leader and uses rank j in all
other parts. The zero fallback for out-of-range indices is never used below. -/
private def rankAt (pos : ∀ i, 0 < m i) (ℓ : I) (j : ℕ) (i : I) : Fin (m i) :=
  if i = ℓ then ⟨0,pos i⟩ else if h : j < m i then ⟨j,h⟩ else ⟨0,pos i⟩

theorem threshold_tail (miss : Missing G slot Δ) (size : ∀ i, J + L ≤ m i)
    (hL : 0 < L) (T : Sample m → ℕ)
    (least : ∀ σ t, Extends G slot σ t → T σ ≤ t) (t : ℕ) (ht : 0 < t) (htJ : t ≤ J) :
    (univ.filter (fun σ ↦ t ≤ T σ)).card * L ^ t ≤
      Fintype.card I * Fintype.card (Sample m) * ((Fintype.card I)^2 * Δ) ^ t := by
  have pos (i : I) : 0 < m i := by have := size i; omega
  let r := rankAt pos
  have seq (a : I) : ∀ j < J, ∀ b, b ≠ a → (r a j b).val = j := by
    intro j hj b hb
    have hjb : j < m b := by have := size b; omega
    simp [r, rankAt, hb, hjb]
  have zero (a : I) (j : ℕ) : (r a j a).val = 0 := by simp [r, rankAt]
  let S (a : I) := failures G slot (r a) t
  have sub : univ.filter (fun σ ↦ t ≤ T σ) ⊆ univ.biUnion S := by
    intro σ hσ
    have hs := (mem_filter.mp hσ).2
    by_contra hn
    have he : Extends G slot σ (t-1) := by
      intro a
      have ex : ∃ j < t, G.IsClique (Set.range (trial slot (r a) j σ)) := by
        by_contra! hno
        exact hn (mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _,hno⟩⟩)
      obtain ⟨j,hj,hcl⟩ := ex
      refine ⟨r a j, zero a j, ?_, hcl⟩
      intro b
      by_cases hb : b = a
      · subst b
        rw [zero]
        exact Nat.zero_le _
      · rw [seq a j (hj.trans_le htJ) b hb]
        omega
    have h := least σ (t-1) he
    omega
  calc
    _ ≤ (∑ a, (S a).card) * L ^ t :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ a, (S a).card * L ^ t := Finset.sum_mul _ _ _
    _ ≤ ∑ _a : I, Fintype.card (Sample m) * ((Fintype.card I)^2 * Δ) ^ t :=
      sum_le_sum (fun a _ ↦ leader_tail miss size (seq a) t htJ)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_assoc]

/-- Geometric tail summation in counts; the denominator is the number of
all samples. This does not assume the random variable has independent levels. -/
theorem geometric_moment {Ω : Type} [Fintype Ω] (T : Ω → ℕ)
    (bound : ∀ σ, T σ ≤ J) {A k : ℕ} (hL : 0 < L)
    (tail : ∀ t : ℕ, 0 < t → t ≤ J →
      (univ.filter (fun σ ↦ t ≤ T σ)).card * L ^ t ≤ k * Fintype.card Ω * A ^ t)
    {Q ρ : ℝ} (hQ : 0 ≤ Q) (hρ : ρ = Q * A / L) (hρ' : ρ < 1) :
    (∑ σ, Q ^ T σ) ≤ (Fintype.card Ω : ℝ) * (1 + k * ρ / (1 - ρ)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hρ₀ : 0 ≤ ρ := by rw [hρ]; positivity
  let S (t : ℕ) := univ.filter (fun σ ↦ t ≤ T σ)
  have step (t : ℕ) (ht : 0 < t) (htJ : t ≤ J) :
      ((S t).card : ℝ) * Q ^ t ≤ (k : ℝ) * Fintype.card Ω * ρ ^ t := by
    have H : ((S t).card : ℝ) * (L : ℝ) ^ t ≤
        (k : ℝ) * Fintype.card Ω * (A : ℝ) ^ t := by
      unfold S
      exact_mod_cast tail t ht htJ
    rw [hρ, div_pow, mul_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hL' _)]
    calc
      _ = (((S t).card : ℝ) * (L : ℝ) ^ t) * Q ^ t := by ring
      _ ≤ ((k : ℝ) * Fintype.card Ω * (A : ℝ) ^ t) * Q ^ t :=
        mul_le_mul_of_nonneg_right H (pow_nonneg hQ _)
      _ = _ := by ring
  have hg : (∑ j ∈ range J, ρ ^ (j+1)) ≤ ρ / (1-ρ) := by
    rw [le_div_iff₀ (sub_pos.mpr hρ'), sum_mul]
    calc
      _ = ∑ j ∈ range J, (ρ ^ (j+1) - ρ ^ (j+1+1)) := by
        apply sum_congr rfl
        intro j _
        rw [mul_sub, mul_one, pow_succ ρ (j+1)]
      _ = ρ - ρ ^ (J+1) := by
        rw [Finset.sum_range_sub' (fun j ↦ ρ ^ (j+1)), zero_add, pow_one]
      _ ≤ _ := sub_le_self _ (pow_nonneg hρ₀ _)
  have one (σ : Ω) : Q ^ T σ ≤
      1 + ∑ j ∈ range J, (if j+1 ≤ T σ then Q ^ (j+1) else 0) := by
    have h := bound σ
    cases he : T σ with
    | zero => simp
    | succ i =>
      have hsum : Q ^ (i+1) ≤
          ∑ j ∈ range J, (if j+1 ≤ i+1 then Q ^ (j+1) else 0) := by
        have hn (j : ℕ) (_hj : j ∈ range J) :
            0 ≤ (if j+1 ≤ i+1 then Q ^ (j+1) else 0) := by split <;> positivity
        have H := Finset.single_le_sum hn (mem_range.mpr (show i < J by omega))
        simpa only [ite_eq_left (le_refl (i+1))] using H
      exact hsum.trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ∑ σ, (1 + ∑ j ∈ range J, (if j+1 ≤ T σ then Q ^ (j+1) else 0)) :=
      sum_le_sum (fun σ _ ↦ one σ)
    _ = (Fintype.card Ω : ℝ) + ∑ j ∈ range J, ((S (j+1)).card : ℝ) * Q ^ (j+1) := by
      rw [sum_add_distrib, sum_comm]
      simp only [← sum_filter, sum_const, card_univ, nsmul_eq_mul, mul_one, S]
    _ ≤ (Fintype.card Ω : ℝ) + ∑ j ∈ range J, (k : ℝ) * Fintype.card Ω * ρ ^ (j+1) :=
      add_le_add le_rfl (sum_le_sum (fun j hj ↦ step (j+1) (by omega) (mem_range.mp hj)))
    _ ≤ (Fintype.card Ω : ℝ) + (k : ℝ) * Fintype.card Ω * (ρ / (1-ρ)) := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity))
    _ = _ := by ring

/-- Plug in Q = k^k. Its power Q^(T σ) is exactly the chamber inflation k^(k*T σ). -/
theorem leader_moment (miss : Missing G slot Δ) (size : ∀ i, J + L ≤ m i)
    (hL : 0 < L) (T : Sample m → ℕ) (bound : ∀ σ, T σ ≤ J)
    (least : ∀ σ t, Extends G slot σ t → T σ ≤ t)
    {ρ : ℝ} (hρ : ρ = (Fintype.card I : ℝ) ^ (Fintype.card I) *
      (((Fintype.card I)^2 * Δ : ℕ) : ℝ) / L) (hρ' : ρ < 1) :
    (∑ σ, (Fintype.card I : ℝ) ^ (Fintype.card I * T σ)) ≤
      (Fintype.card (Sample m) : ℝ) * (1 + Fintype.card I * ρ / (1-ρ)) := by
  simp only [pow_mul]
  exact geometric_moment (Q := (Fintype.card I : ℝ) ^ Fintype.card I)
    T bound hL (threshold_tail miss size hL T least)
    (by positivity) hρ hρ'

/-- Greedy step: in a not-yet-used part, at most |S|Δ ranks are forbidden. -/
private theorem avoid (miss : Missing G slot Δ) (len : ∀ i, J < m i)
    (budget : Fintype.card I * Δ ≤ J) (σ : Sample m) (p : ∀ i, Fin (m i))
    (S : Finset I) (b : I) (hb : b ∉ S) :
    ∃ j : Fin (m b), j.val ≤ J ∧
      ∀ a ∈ S, G.Adj (slot a (σ a (p a))) (slot b (σ b j)) := by
  let F (a : I) := univ.filter (fun j : Fin (m b) ↦
    ¬G.Adj (slot a (σ a (p a))) (slot b (σ b j)))
  have cap (a : I) (ha : a ∈ S) : (F a).card ≤ Δ := by
    have hab : a ≠ b := fun he ↦ hb (he ▸ ha)
    refine le_trans ?_ (miss a b hab (σ a (p a)))
    refine Finset.card_le_card_of_injOn (σ b) ?_ (σ b).injective.injOn
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have few : (S.biUnion F).card ≤ J := by
    refine card_biUnion_le.trans ((sum_le_sum cap).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right Δ (card_le_univ S)).trans budget
  let u : Fin (m b) := ⟨J,len b⟩
  by_contra! hn
  have sub' : Iic u ⊆ S.biUnion F := by
    intro j hj
    have hju : j ≤ u := Finset.mem_Iic.mp hj
    have hj' : j.val ≤ J := hju
    obtain ⟨a,ha,hadj⟩ := hn j hj'
    exact mem_biUnion.mpr ⟨a,ha, mem_filter.mpr ⟨mem_univ _,hadj⟩⟩
  have H := (card_le_card sub').trans few
  rw [Fin.card_Iic] at H
  exact Nat.not_succ_le_self J H

theorem greedy (miss : Missing G slot Δ) (len : ∀ i, J < m i)
    (budget : Fintype.card I * Δ ≤ J) (σ : Sample m) : Extends G slot σ J := by
  intro ℓ
  have aux (S : Finset I) (hle : ℓ ∉ S) :
      ∃ p : (∀ i, Fin (m i)), (p ℓ).val = 0 ∧ (∀ i, (p i).val ≤ J) ∧
        ∀ a ∈ insert ℓ S, ∀ b ∈ insert ℓ S, a ≠ b →
          G.Adj (slot a (σ a (p a))) (slot b (σ b (p b))) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun i ↦ ⟨0, by have := len i; omega⟩, rfl, fun i ↦ Nat.zero_le _, ?_⟩
      intro a ha b hb hab
      simp only [notMem_empty, or_false, mem_insert] at ha hb
      exact False.elim (hab (ha.trans hb.symm))
    | @insert b S hb ih =>
      have hlb : ℓ ≠ b := fun he ↦ hle (mem_insert.mpr (.inl he))
      have hls : ℓ ∉ S := fun h ↦ hle (mem_insert.mpr (.inr h))
      obtain ⟨p,hp,hj,hadj⟩ := ih hls
      have hb' : b ∉ insert ℓ S := by simp [hlb.symm,hb]
      obtain ⟨j,hj',hnew⟩ := avoid miss len budget σ p (insert ℓ S) b hb'
      refine ⟨Function.update p b j, ?_, ?_, ?_⟩
      · rwa [Function.update_of_ne hlb]
      · intro i
        by_cases hi : i = b
        · subst i
          rwa [Function.update_self]
        · rw [Function.update_of_ne hi]
          exact hj i
      · have old (i : I) (hi : i ∈ insert ℓ (insert b S)) (h : i ≠ b) :
            i ∈ insert ℓ S := by
          simp only [mem_insert] at hi ⊢
          tauto
        intro a ha z hz haz
        by_cases hab : a = b
        · subst a
          rw [Function.update_self, Function.update_of_ne haz.symm]
          exact (hnew z (old z hz haz.symm)).symm
        by_cases hzb : z = b
        · subst z
          rw [Function.update_self, Function.update_of_ne hab]
          exact hnew a (old a ha hab)
        rw [Function.update_of_ne hab, Function.update_of_ne hzb]
        exact hadj _ (old _ ha hab) _ (old _ hz hzb) haz
  obtain ⟨p,hp,hj,hadj⟩ := aux (univ.erase ℓ) (notMem_erase _ _)
  rw [insert_erase (mem_univ ℓ)] at hadj
  refine ⟨p,hp,hj,?_⟩
  intro x hx y hy hxy
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact hadj _ (mem_univ a) _ (mem_univ b)
    (fun h ↦ hxy (congrArg (fun i ↦ slot i (σ i (p i))) h))

/-- The finite statement for use by the chamber-volume estimate. -/
theorem exists_leader_moment (miss : Missing G slot Δ) (size : ∀ i, J + L ≤ m i)
    (hL : 0 < L) (budget : Fintype.card I * Δ ≤ J)
    {ρ : ℝ} (hρ : ρ = (Fintype.card I : ℝ) ^ (Fintype.card I) *
      (((Fintype.card I)^2 * Δ : ℕ) : ℝ) / L) (hρ' : ρ < 1) :
    ∃ T : Sample m → ℕ, (∀ σ, T σ ≤ J) ∧ (∀ σ, Extends G slot σ (T σ)) ∧
      (∑ σ, (Fintype.card I : ℝ) ^ (Fintype.card I * T σ)) ≤
        (Fintype.card (Sample m) : ℝ) * (1 + Fintype.card I * ρ / (1-ρ)) := by
  have len (i : I) : J < m i := by have := size i; omega
  have good (σ : Sample m) := greedy miss len budget σ
  have ex (σ : Sample m) : ∃ t : ℕ, Extends G slot σ t := ⟨J, good σ⟩
  let T (σ : Sample m) := Nat.find (ex σ)
  have least (σ : Sample m) (t : ℕ) (h : Extends G slot σ t) : T σ ≤ t :=
    Nat.find_min' (ex σ) h
  have bd (σ : Sample m) : T σ ≤ J := least σ J (good σ)
  exact ⟨T,bd,fun σ ↦ Nat.find_spec (ex σ),leader_moment miss size hL T bd least hρ hρ'⟩

#print axioms count_swaps
#print axioms leader_tail
#print axioms threshold_tail
#print axioms geometric_moment
#print axioms greedy
#print axioms exists_leader_moment
end
end KiwiLean.P6b.Tail
