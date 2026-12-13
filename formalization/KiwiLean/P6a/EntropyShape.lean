module

public import KiwiLean.P6a.EntropyTriple

/-! Compactness and the structure of entropy minimizers. -/
@[expose] public section
namespace KiwiLean.P6a.Entropy
open Real Set Finset
noncomputable section

variable {ι : Type*} [Fintype ι] {z : ι → ℝ}

/-- The feasible set is compact even when some entries are zero. -/
private lemma maximize (hn : ∀ i, 0 ≤ z i) (hs : ∑ i, z i = 1) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∑ i, p i ^ 2) = ∑ i, z i ^ 2 ∧
      (∑ i, z i * log (z i)) ≤ ∑ i, p i * log (p i) ∧
      ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i) = 1 →
        (∑ i, y i ^ 2) = ∑ i, p i ^ 2 →
        (∑ i, y i * log (y i)) ≤ ∑ i, p i * log (p i) := by
  let S := {y : ι → ℝ | (∑ i, y i) = 1 ∧ (∑ i, y i^2) = ∑ i, z i^2}
  let T := Icc (0 : ι → ℝ) 1 ∩ S
  have hc : IsClosed S := by
    exact (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i))
      continuous_const).inter (isClosed_eq
        (continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)) continuous_const)
  have ht : IsCompact T := isCompact_Icc.inter_right hc
  have mem (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (h : ∑ i, y i = 1)
      (hq : (∑ i, y i ^ 2) = ∑ i, z i ^ 2) : y ∈ T := by
    refine ⟨⟨hy, fun i => ?_⟩, h, hq⟩
    exact (single_le_sum (s := univ) (f := y) (fun j _ => hy j) (mem_univ i)).trans_eq h
  have hz := mem z hn hs rfl
  have hobj : Continuous (fun y : ι → ℝ => ∑ i, y i * log (y i)) :=
    continuous_finsetSum _ (fun i _ => continuous_mul_log.comp (continuous_apply i))
  obtain ⟨p, hp, hm⟩ := ht.exists_isMaxOn ⟨z, hz⟩ hobj.continuousOn
  exact ⟨p, hp.1.1, hp.2.1, hp.2.2, hm hz,
    fun y hy h hq => hm (mem y hy h (hq.trans hp.2.2))⟩

private lemma no_triple {p : ι → ℝ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i) = 1 →
      (∑ i, y i ^ 2) = ∑ i, p i ^ 2 →
      (∑ i, y i * log (y i)) ≤ ∑ i, p i * log (p i))
    {i j k : ι} (hjk : j ≠ k) (hk : 0 < p k) (hkj : p k ≤ p j)
    (hji : p j < p i) : False := by
  classical
  have hij := ne_of_apply_ne p hji.ne'
  have hik := ne_of_apply_ne p (hkj.trans_lt hji).ne'
  obtain ⟨a,b,c,ha,hb,hc,hm,hq,hl⟩ := improve hk hkj hji
  let y (l : ι) := if l = i then a else if l = j then b else if l = k then c else p l
  have he (f : ℝ → ℝ) : ∑ l, f (y l) =
      (∑ l, f (p l)) + (f a + f b + f c) - (f (p i) + f (p j) + f (p k)) := by
    have e (l : ι) : f (y l) = f (p l) + (if l = i then f a - f (p i) else 0) +
        (if l = j then f b - f (p j) else 0) + (if l = k then f c - f (p k) else 0) := by
      by_cases hi : l = i
      · subst l; simp [y, hij, hik]
      by_cases hj : l = j
      · subst l; simp [y, hi, hjk]
      by_cases hk' : l = k
      · subst l; simp [y, hi, hj]
      simp [y, hi, hj, hk']
    simp_rw [e, sum_add_distrib]
    simp
    ring
  have hpos (l : ι) : 0 ≤ y l := by
    unfold y
    split_ifs <;> first | exact ha.le | exact hb.le | exact hc.le | exact hn l
  have hmass : ∑ i, y i = 1 := by linarith only [hs, hm, he (fun x => x)]
  have hsquare : (∑ i, y i^2) = ∑ i, p i^2 := by linarith only [hq, he (fun x => x^2)]
  linarith only [hmax y hpos hmass hsquare, he (fun x => x * log x), hl]

/-- A maximizing vector has k equal positive entries a and at most
one other positive entry b, strictly smaller than a. The identity
for arbitrary test functions determines all nonzero multiplicities. -/
theorem optimal_shape {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hmax : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i) = 1 →
      (∑ i, y i ^ 2) = ∑ i, p i ^ 2 →
      (∑ i, y i * log (y i)) ≤ ∑ i, p i * log (p i)) :
    ∃ (k : ℕ) (a b : ℝ), 1 ≤ k ∧ 0 < a ∧ 0 ≤ b ∧ b < a ∧
      ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i, f (p i) = k * f a + f b := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
    by_contra! h
    have := sum_eq_zero (s := univ) (f := p) (fun i _ => le_antisymm (h i) (hp i))
    linarith
  obtain ⟨i, _, hi⟩ := univ.exists_max_image p ⟨j, mem_univ j⟩
  let a := p i
  have ha : 0 < a := hj.trans_le (hi j (mem_univ _))
  let M := univ.filter (fun l => p l = a)
  let S := univ.filter (fun l => 0 < p l ∧ p l < a)
  have hk : 1 ≤ M.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hS : S.card ≤ 1 := by
    refine card_le_one.mpr fun l hl r hr => ?_
    obtain ⟨_, hl₁, hl₂⟩ := mem_filter.mp hl
    obtain ⟨_, hr₁, hr₂⟩ := mem_filter.mp hr
    by_contra hne
    rcases le_total (p l) (p r) with h | h
    · exact no_triple hp hm hmax (Ne.symm hne) hl₁ h hr₂
    · exact no_triple hp hm hmax hne hr₁ h hl₂
  obtain ⟨b, hb, hba, hsmall⟩ :
      ∃ b : ℝ, 0 ≤ b ∧ b < a ∧ ∀ f : ℝ → ℝ, f 0 = 0 → ∑ l ∈ S, f (p l) = f b := by
    rcases Nat.eq_zero_or_pos S.card with h0 | h1
    · exact ⟨0, le_rfl, ha, fun f hf => by simp [card_eq_zero.mp h0, hf]⟩
    obtain ⟨l, hl⟩ := card_eq_one.mp (le_antisymm hS h1)
    exact ⟨p l, hp _, (mem_filter.mp (show l ∈ S by simp [hl])).2.2, fun f _ => by simp [hl]⟩
  have he (f : ℝ → ℝ) (hf : f 0 = 0) : ∑ l, f (p l) = M.card * f a + f b := by
    rw [← hsmall f hf, ← nsmul_eq_mul, ← sum_const]
    unfold M S
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rcases eq_or_lt_of_le (hp l) with hl | hl
    · simp [← hl, hf, ha.ne]
    rcases eq_or_lt_of_le (hi l (mem_univ _)) with h | h
    · change p l = a at h
      simp [h]
    · change p l < a at h
      simp [hl, h, h.ne]
  exact ⟨M.card, a, b, hk, ha, hb, hba, he⟩

/-- Every law can be replaced at fixed collision probability by one with
k equal positive entries and at most one smaller positive entry. -/
theorem shape (hn : ∀ i, 0 ≤ z i) (hs : ∑ i, z i = 1) :
    ∃ (k : ℕ) (a b : ℝ), 1 ≤ k ∧ 0 < a ∧ 0 ≤ b ∧ b ≤ a ∧
      k*a+b = 1 ∧ k*a^2+b^2 = ∑ i, z i^2 ∧
      (∑ i, z i * log (z i)) ≤ k*(a * log a) + b * log b := by
  obtain ⟨p, hp, hm, hq, hl, hmax⟩ := maximize hn hs
  obtain ⟨k, a, b, hk, ha, hb, hba, he⟩ := optimal_shape hp hm hmax
  exact ⟨k, a, b, hk, ha, hb, hba.le, (he (fun x => x) rfl).symm.trans hm,
    (he (fun x => x^2) (by simp)).symm.trans hq,
    hl.trans_eq (he (fun x => x * log x) (by simp))⟩

end
end KiwiLean.P6a.Entropy
