module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0696

open scoped BigOperators

noncomputable section

variable {D : ℕ}

def permVec (σ : Equiv.Perm (Fin D)) (j : Fin D) : ℤ := (σ j).val + 1

def normSq (x : Fin D → ℤ) : ℤ := ∑ j, x j ^ 2

def dot (x y : Fin D → ℤ) : ℤ := ∑ j, x j * y j

def NormalSwap (b c : Fin D → ℤ) : Prop :=
  ∃ (r t : Fin D) (a : ℤ), r ≠ t ∧ 0 < a ∧
    b r = a ∧ c r = a + 1 ∧ b t = a + 1 ∧ c t = a ∧
    ∀ j, j ≠ r → j ≠ t → b j = c j

lemma permVec_normSq (σ : Equiv.Perm (Fin D)) :
    normSq (permVec σ) = ∑ j : Fin D, ((j : Fin D).val + 1 : ℤ) ^ 2 := by
  unfold normSq permVec
  exact Equiv.sum_comp σ (fun j ↦ ((j : Fin D).val + 1 : ℤ) ^ 2)

lemma normSq_add_add_normSq_sub (x y : Fin D → ℤ) :
    normSq (x + y) + normSq (x - y) = 2 * normSq x + 2 * normSq y := by
  unfold normSq
  rw [← Finset.sum_add_distrib]
  calc
    (∑ j, ((x + y) j ^ 2 + (x - y) j ^ 2)) = ∑ j, (2 * x j ^ 2 + 2 * y j ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    _ = 2 * (∑ j, x j ^ 2) + 2 * (∑ j, y j ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma dot_add_sub (x y : Fin D → ℤ) :
    dot (x + y) (x - y) = normSq x - normSq y := by
  unfold dot normSq
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

lemma sum_ite_two {α : Type*} [Fintype α] [DecidableEq α] {r t : α}
    (hrt : r ≠ t) (u v : ℤ) :
    (∑ j, if j = r then u else if j = t then v else 0) = u + v := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ r]
  let t' : {j // j ≠ r} := ⟨t, Ne.symm hrt⟩
  rw [Fintype.sum_eq_add_sum_subtype_ne _ t']
  have hrt' : t ≠ r := Ne.symm hrt
  have hzero : (∑ x : {x // x ≠ t'},
      if (x.val : α) = r then u else if (x.val : α) = t then v else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hxr : (x.val : α) ≠ r := x.val.property
    have hxt : (x.val : α) ≠ t := by
      intro h
      apply x.property
      apply Subtype.ext
      exact h
    simp [hxr, hxt]
  simp [t', hrt', hzero]

lemma sum_ite_three {α : Type*} [Fintype α] [DecidableEq α] {r t k : α}
    (hrt : r ≠ t) (hrk : r ≠ k) (htk : t ≠ k) (u v w : ℤ) :
    (∑ j, if j = r then u else if j = t then v else if j = k then w else 0) = u + v + w := by
  classical
  calc
    (∑ j, if j = r then u else if j = t then v else if j = k then w else 0) =
        ∑ j, ((if j = r then u else 0) + (if j = t then v else 0) +
          (if j = k then w else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hjr : j = r
      · subst j
        simp [hrt, hrk]
      · by_cases hjt : j = t
        · subst j
          simp [hjr, htk]
        · by_cases hjk : j = k
          · subst j
            simp [hjr, hjt]
          · simp [hjr, hjt, hjk]
    _ = u + v + w := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp

lemma normSq_eq_three_add_remainder (x : Fin D → ℤ) {r t k : Fin D}
    (hrt : r ≠ t) (hrk : r ≠ k) (htk : t ≠ k) :
    normSq x = x r ^ 2 + x t ^ 2 + x k ^ 2 +
      ∑ j, if j = r ∨ j = t ∨ j = k then 0 else x j ^ 2 := by
  let special : Fin D → ℤ := fun j ↦
    if j = r then x r ^ 2 else if j = t then x t ^ 2 else if j = k then x k ^ 2 else 0
  let remainder : Fin D → ℤ := fun j ↦ if j = r ∨ j = t ∨ j = k then 0 else x j ^ 2
  have hpoint : ∀ j, special j + remainder j = x j ^ 2 := by
    intro j
    by_cases hjr : j = r
    · subst j
      simp [special, remainder]
    · by_cases hjt : j = t
      · subst j
        simp [special, remainder, Ne.symm hrt, htk]
      · by_cases hjk : j = k
        · subst j
          simp [special, remainder, Ne.symm hrk, Ne.symm htk]
        · simp [special, remainder, hjr, hjt, hjk]
  calc
    normSq x = ∑ j, (special j + remainder j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (hpoint j).symm
    _ = (∑ j, special j) + ∑ j, remainder j := Finset.sum_add_distrib
    _ = x r ^ 2 + x t ^ 2 + x k ^ 2 + ∑ j, remainder j := by
      rw [show (∑ j, special j) = x r ^ 2 + x t ^ 2 + x k ^ 2 from
        sum_ite_three hrt hrk htk _ _ _]
    _ = _ := rfl

lemma permVec_injective (σ : Equiv.Perm (Fin D)) : Function.Injective (permVec σ) := by
  intro x y h
  apply σ.injective
  apply Fin.ext
  have h' := h
  unfold permVec at h'
  omega

def SkipCycle (b c : Fin D → ℤ) : Prop :=
  ∃ (r s t : Fin D) (a : ℤ), r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ 0 < a ∧
    b r = a ∧ c r = a + 1 ∧ b s = a + 2 ∧ c s = a ∧
    b t = a + 1 ∧ c t = a + 2 ∧
    ∀ j, j ≠ r → j ≠ s → j ≠ t → b j = c j

lemma skipCycle_normSq_sub {b c : Fin D → ℤ} (h : SkipCycle b c) :
    normSq (b - c) = 6 := by
  obtain ⟨r, s, t, a, hrs, hrt, hst, ha, hbr, hcr, hbs, hcs, hbt, hct, hother⟩ := h
  have he : ∀ j, (b - c) j = if j = r then -1 else if j = s then 2 else if j = t then -1 else 0 := by
    intro j
    by_cases hjr : j = r
    · subst j
      simp [hbr, hcr]
    · by_cases hjs : j = s
      · subst j
        simp [hbs, hcs, Ne.symm hrs]
      · by_cases hjt : j = t
        · subst j
          simp [hbt, hct, Ne.symm hrt, Ne.symm hst]
        · simp [hother j hjr hjs hjt, hjr, hjs, hjt]
  unfold normSq
  simp_rw [he]
  norm_num
  exact sum_ite_three hrs hrt hst 1 4 1

lemma normalSwap_normSq_sub {b c : Fin D → ℤ} (h : NormalSwap b c) :
    normSq (b - c) = 2 := by
  obtain ⟨r, t, a, hrt, ha, hbr, hcr, hbt, hct, hother⟩ := h
  have hrt' : t ≠ r := Ne.symm hrt
  have he : ∀ j, (b - c) j = if j = r then -1 else if j = t then 1 else 0 := by
    intro j
    by_cases hjr : j = r
    · subst j
      simp [hbr, hcr]
    · by_cases hjt : j = t
      · subst j
        simp [hbt, hct, hrt']
      · simp [hother j hjr hjt, hjr, hjt]
  unfold normSq
  simp_rw [he]
  simpa using (sum_ite_two hrt 1 1)

lemma coord_sq_le_normSq (x : Fin D → ℤ) (j : Fin D) : x j ^ 2 ≤ normSq x := by
  unfold normSq
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ j)

lemma coord_bounds_of_normSq_eq_two {x : Fin D → ℤ} (hx : normSq x = 2) (j : Fin D) :
    -1 ≤ x j ∧ x j ≤ 1 := by
  have h := coord_sq_le_normSq x j
  rw [hx] at h
  constructor <;> nlinarith [sq_nonneg (x j)]

lemma coord_bounds_of_normSq_eq_six {x : Fin D → ℤ} (hx : normSq x = 6) (j : Fin D) :
    -2 ≤ x j ∧ x j ≤ 2 := by
  have h := coord_sq_le_normSq x j
  rw [hx] at h
  constructor <;> nlinarith [sq_nonneg (x j)]

theorem unique_sum_of_normalSwap {p q b c : Fin D → ℤ}
    (hp : ∃ σ, p = permVec σ) (hq : ∃ σ, q = permVec σ)
    (hb : ∃ σ, b = permVec σ) (hc : ∃ σ, c = permVec σ)
    (hbc : NormalSwap b c) (hsum : p + q = b + c) :
    (p = b ∧ q = c) ∨ (p = c ∧ q = b) := by
  classical
  obtain ⟨σ, hσ⟩ := hp
  obtain ⟨τ, hτ⟩ := hq
  obtain ⟨β, hβ⟩ := hb
  obtain ⟨γ, hγ⟩ := hc
  have hnormp : normSq p = normSq b := by
    rw [hσ, hβ, permVec_normSq, permVec_normSq]
  have hnormq : normSq q = normSq b := by
    rw [hτ, hβ, permVec_normSq, permVec_normSq]
  have hnormc : normSq c = normSq b := by
    rw [hγ, hβ, permVec_normSq, permVec_normSq]
  have heNorm := normalSwap_normSq_sub hbc
  obtain ⟨r, t, a, hrt, ha, hbr, hcr, hbt, hct, hother⟩ := hbc
  have hrt' : t ≠ r := Ne.symm hrt
  let d := p - q
  let e := b - c
  let s := p + q
  have hnormd : normSq d = 2 := by
    have hpq := normSq_add_add_normSq_sub p q
    have hbc' := normSq_add_add_normSq_sub b c
    have hs : normSq (p + q) = normSq (b + c) := by rw [hsum]
    dsimp [d]
    nlinarith
  have hdot : dot s d = 0 := by
    dsimp [s, d]
    rw [dot_add_sub, hnormp, hnormq, sub_self]
  have hparity : ∀ j, (s j) % 2 = (d j) % 2 := by
    intro j
    have h : s j - d j = 2 * q j := by
      dsimp [s, d]
      ring
    omega
  have hsr : s r = 2 * a + 1 := by
    dsimp [s]
    have h := congrFun hsum r
    simp only [Pi.add_apply, hbr, hcr] at h
    linarith
  have hst : s t = 2 * a + 1 := by
    dsimp [s]
    have h := congrFun hsum t
    simp only [Pi.add_apply, hbt, hct] at h
    linarith
  have hsother : ∀ j, j ≠ r → j ≠ t → s j = 2 * b j := by
    intro j hjr hjt
    dsimp [s]
    have h := congrFun hsum j
    simp only [Pi.add_apply] at h
    have ho := hother j hjr hjt
    linarith
  have hbounds : ∀ j, -1 ≤ d j ∧ d j ≤ 1 :=
    fun j ↦ coord_bounds_of_normSq_eq_two hnormd j
  have hdr : d r = 1 ∨ d r = -1 := by
    have hb := hbounds r
    have hp := hparity r
    rw [hsr] at hp
    omega
  have hdt : d t = 1 ∨ d t = -1 := by
    have hb := hbounds t
    have hp := hparity t
    rw [hst] at hp
    omega
  have hdother : ∀ j, j ≠ r → j ≠ t → d j = 0 := by
    intro j hjr hjt
    have hb := hbounds j
    have hp := hparity j
    rw [hsother j hjr hjt] at hp
    omega
  have hde : ∀ j, d j = if j = r then d r else if j = t then d t else 0 := by
    intro j
    by_cases hjr : j = r
    · subst j
      simp
    · by_cases hjt : j = t
      · subst j
        simp [hrt']
      · simp [hjr, hjt, hdother j hjr hjt]
  have he : ∀ j, e j = if j = r then -1 else if j = t then 1 else 0 := by
    intro j
    by_cases hjr : j = r
    · subst j
      simp [hbr, hcr, e]
    · by_cases hjt : j = t
      · subst j
        simp [hbt, hct, hrt', e]
      · simp [hother j hjr hjt, hjr, hjt, e]
  have hdotEval : dot s d = s r * d r + s t * d t := by
    unfold dot
    calc
      (∑ j, s j * d j) = ∑ j, if j = r then s r * d r else if j = t then s t * d t else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hjr : j = r
        · subst j
          simp
        · by_cases hjt : j = t
          · subst j
            simp [hrt']
          · simp [hjr, hjt, hdother j hjr hjt]
      _ = s r * d r + s t * d t := sum_ite_two hrt _ _
  have hfactor : (2 * a + 1) * (d r + d t) = 0 := by
    calc
      (2 * a + 1) * (d r + d t) = s r * d r + s t * d t := by rw [hsr, hst]; ring
      _ = 0 := by rw [← hdotEval, hdot]
  have hsigns : d r + d t = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (by linarith)
  rcases hdr with hdr | hdr <;> rcases hdt with hdt | hdt
  · linarith
  · right
    have hdeq : d = -e := by
      funext j
      change d j = -e j
      rw [hde j, he j]
      by_cases hjr : j = r
      · subst j
        simp [hdr]
      · by_cases hjt : j = t
        · subst j
          simp [hdt, hrt']
        · simp [hjr, hjt]
    constructor
    · funext j
      have h₁ := congrFun hsum j
      have h₂ := congrFun hdeq j
      simp only [Pi.add_apply] at h₁
      dsimp [d, e] at h₂
      linarith
    · funext j
      have h₁ := congrFun hsum j
      have h₂ := congrFun hdeq j
      simp only [Pi.add_apply] at h₁
      dsimp [d, e] at h₂
      linarith
  · left
    have hdeq : d = e := by
      funext j
      rw [hde j, he j]
      by_cases hjr : j = r
      · subst j
        simp [hdr]
      · by_cases hjt : j = t
        · subst j
          simp [hdt, hrt']
        · simp [hjr, hjt]
    constructor
    · funext j
      have h₁ := congrFun hsum j
      have h₂ := congrFun hdeq j
      simp only [Pi.add_apply] at h₁
      dsimp [d, e] at h₂
      linarith
    · funext j
      have h₁ := congrFun hsum j
      have h₂ := congrFun hdeq j
      simp only [Pi.add_apply] at h₁
      dsimp [d, e] at h₂
      linarith
  · linarith

theorem unique_sum_of_skipCycle {p q b c : Fin D → ℤ}
    (hp : ∃ σ, p = permVec σ) (hq : ∃ σ, q = permVec σ)
    (hb : ∃ σ, b = permVec σ) (hc : ∃ σ, c = permVec σ)
    (hbc : SkipCycle b c) (hsum : p + q = b + c) :
    (p = b ∧ q = c) ∨ (p = c ∧ q = b) := by
  classical
  obtain ⟨σ, hσ⟩ := hp
  obtain ⟨τ, hτ⟩ := hq
  obtain ⟨β, hβ⟩ := hb
  obtain ⟨γ, hγ⟩ := hc
  have hnormp : normSq p = normSq b := by
    rw [hσ, hβ, permVec_normSq, permVec_normSq]
  have hnormq : normSq q = normSq b := by
    rw [hτ, hβ, permVec_normSq, permVec_normSq]
  have hnormc : normSq c = normSq b := by
    rw [hγ, hβ, permVec_normSq, permVec_normSq]
  have heNorm := skipCycle_normSq_sub hbc
  obtain ⟨r, u, t, a, hru, hrt, hut, ha, hbr, hcr, hbu, hcu, hbt, hct, hother⟩ := hbc
  let d := p - q
  let e := b - c
  let s := p + q
  have hnormd : normSq d = 6 := by
    have hpq := normSq_add_add_normSq_sub p q
    have hbc' := normSq_add_add_normSq_sub b c
    have hs : normSq (p + q) = normSq (b + c) := by rw [hsum]
    dsimp [d]
    nlinarith
  have hdot : dot s d = 0 := by
    dsimp [s, d]
    rw [dot_add_sub, hnormp, hnormq, sub_self]
  have hparity : ∀ j, (s j) % 2 = (d j) % 2 := by
    intro j
    have h : s j - d j = 2 * q j := by
      dsimp [s, d]
      ring
    omega
  have hsr : s r = 2 * a + 1 := by
    dsimp [s]
    have h := congrFun hsum r
    simp only [Pi.add_apply, hbr, hcr] at h
    linarith
  have hsu : s u = 2 * a + 2 := by
    dsimp [s]
    have h := congrFun hsum u
    simp only [Pi.add_apply, hbu, hcu] at h
    linarith
  have hst : s t = 2 * a + 3 := by
    dsimp [s]
    have h := congrFun hsum t
    simp only [Pi.add_apply, hbt, hct] at h
    linarith
  have hsother : ∀ j, j ≠ r → j ≠ u → j ≠ t → s j = 2 * b j := by
    intro j hjr hju hjt
    dsimp [s]
    have h := congrFun hsum j
    simp only [Pi.add_apply] at h
    have ho := hother j hjr hju hjt
    linarith
  have hseven : ∀ j, j ≠ r → j ≠ t → (s j) % 2 = 0 := by
    intro j hjr hjt
    by_cases hju : j = u
    · subst j
      rw [hsu]
      omega
    · rw [hsother j hjr hju hjt]
      omega
  have hbounds : ∀ j, -2 ≤ d j ∧ d j ≤ 2 :=
    fun j ↦ coord_bounds_of_normSq_eq_six hnormd j
  have hdr : d r = 1 ∨ d r = -1 := by
    have hb := hbounds r
    have hp := hparity r
    rw [hsr] at hp
    omega
  have hdt : d t = 1 ∨ d t = -1 := by
    have hb := hbounds t
    have hp := hparity t
    rw [hst] at hp
    omega
  have heven : ∀ j, j ≠ r → j ≠ t → d j = -2 ∨ d j = 0 ∨ d j = 2 := by
    intro j hjr hjt
    have hb := hbounds j
    have hp := hparity j
    have hs := hseven j hjr hjt
    rw [hs] at hp
    omega
  have hdr_sq : d r ^ 2 = 1 := by
    rcases hdr with h | h <;> rw [h] <;> norm_num
  have hdt_sq : d t ^ 2 = 1 := by
    rcases hdt with h | h <;> rw [h] <;> norm_num
  have hexists : ∃ k, k ≠ r ∧ k ≠ t ∧ d k ≠ 0 := by
    by_contra h
    have hzero : ∀ k, k ≠ r → k ≠ t → d k = 0 := by
      intro k hkr hkt
      by_contra hk
      exact h ⟨k, hkr, hkt, hk⟩
    have hde : ∀ j, d j = if j = r then d r else if j = t then d t else 0 := by
      intro j
      by_cases hjr : j = r
      · subst j
        simp
      · by_cases hjt : j = t
        · subst j
          simp [hjr]
        · simp [hjr, hjt, hzero j hjr hjt]
    have hnorm_two : normSq d = 2 := by
      unfold normSq
      calc
        (∑ j, d j ^ 2) = ∑ j, if j = r then d r ^ 2 else if j = t then d t ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hde j]
          by_cases hjr : j = r
          · subst j
            simp
          · by_cases hjt : j = t
            · subst j
              simp [hjr]
            · simp [hjr, hjt]
        _ = d r ^ 2 + d t ^ 2 := sum_ite_two hrt _ _
        _ = 2 := by rw [hdr_sq, hdt_sq]; norm_num
    linarith
  obtain ⟨k, hkr, hkt, hk0⟩ := hexists
  have hdk : d k = -2 ∨ d k = 2 := by
    rcases heven k hkr hkt with h | h | h
    · exact Or.inl h
    · exact (hk0 h).elim
    · exact Or.inr h
  have hdk_sq : d k ^ 2 = 4 := by
    rcases hdk with h | h <;> rw [h] <;> norm_num
  have hrem : (∑ j, if j = r ∨ j = t ∨ j = k then 0 else d j ^ 2) = 0 := by
    have h := normSq_eq_three_add_remainder d hrt (Ne.symm hkr) (Ne.symm hkt)
    rw [hnormd, hdr_sq, hdt_sq, hdk_sq] at h
    linarith
  have hdother : ∀ j, j ≠ r → j ≠ t → j ≠ k → d j = 0 := by
    intro j hjr hjt hjk
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun j : Fin D ↦ if j = r ∨ j = t ∨ j = k then 0 else d j ^ 2)
      (by
        intro i _
        split_ifs
        · exact le_rfl
        · exact sq_nonneg (d i))).mp hrem
    have hterm := hzero j (Finset.mem_univ j)
    simpa [hjr, hjt, hjk] using hterm
  have hde : ∀ j, d j = if j = r then d r else if j = t then d t else if j = k then d k else 0 := by
    intro j
    by_cases hjr : j = r
    · subst j
      simp
    · by_cases hjt : j = t
      · subst j
        simp [hjr]
      · by_cases hjk : j = k
        · subst j
          simp [hjr, hjt]
        · simp [hjr, hjt, hjk, hdother j hjr hjt hjk]
  have hdotEval : dot s d = s r * d r + s t * d t + s k * d k := by
    unfold dot
    calc
      (∑ j, s j * d j) = ∑ j, if j = r then s r * d r else if j = t then s t * d t else
        if j = k then s k * d k else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hde j]
        by_cases hjr : j = r
        · subst j
          simp
        · by_cases hjt : j = t
          · subst j
            simp [hjr]
          · by_cases hjk : j = k
            · subst j
              simp [hjr, hjt]
            · simp [hjr, hjt, hjk]
      _ = s r * d r + s t * d t + s k * d k :=
        sum_ite_three hrt (Ne.symm hkr) (Ne.symm hkt) _ _ _
  have hEq : s r * d r + s t * d t + s k * d k = 0 := by
    rw [← hdotEval, hdot]
  have hbpos : ∀ j, 0 < b j := by
    intro j
    rw [hβ]
    unfold permVec
    omega
  have hku : k = u := by
    by_contra hku
    have hsk : s k = 2 * b k := hsother k hkr hku hkt
    rw [hsr, hst, hsk] at hEq
    have hbkpos := hbpos k
    have hb_eq : b k = a + 1 := by
      rcases hdr with hdr | hdr <;> rcases hdt with hdt | hdt <;> rcases hdk with hdk | hdk <;>
        rw [hdr, hdt, hdk] at hEq <;> ring_nf at hEq <;> omega
    apply hkt
    apply permVec_injective β
    simpa only [← hβ] using hb_eq.trans hbt.symm
  subst k
  rw [hsu] at hEq
  have hpatterns : (d r = 1 ∧ d t = 1 ∧ d u = -2) ∨
      (d r = -1 ∧ d t = -1 ∧ d u = 2) := by
    rcases hdr with hdr | hdr <;> rcases hdt with hdt | hdt <;> rcases hdk with hdk | hdk
    all_goals rw [hdr, hdt, hdk] at hEq
    all_goals ring_nf at hEq
    all_goals simp [hdr, hdt, hdk]
    all_goals omega
  have he : ∀ j, e j = if j = r then -1 else if j = u then 2 else if j = t then -1 else 0 := by
    intro j
    by_cases hjr : j = r
    · subst j
      simp [hbr, hcr, e]
    · by_cases hju : j = u
      · subst j
        simp [hbu, hcu, hjr, e]
      · by_cases hjt : j = t
        · subst j
          simp [hbt, hct, hjr, hju, e]
        · simp [hother j hjr hju hjt, hjr, hju, hjt, e]
  have solve_left (hdeq : d = e) : p = b ∧ q = c := by
    constructor
    · funext j
      have h₁ := congrFun hsum j
      have h₂ := congrFun hdeq j
      simp only [Pi.add_apply] at h₁
      dsimp [d, e] at h₂
      linarith
    · funext j
      have h₁ := congrFun hsum j
      have h₂ := congrFun hdeq j
      simp only [Pi.add_apply] at h₁
      dsimp [d, e] at h₂
      linarith
  have solve_right (hdeq : d = -e) : p = c ∧ q = b := by
    constructor
    · funext j
      have h₁ := congrFun hsum j
      have h₂ := congrFun hdeq j
      simp only [Pi.add_apply] at h₁
      dsimp [d, e] at h₂
      linarith
    · funext j
      have h₁ := congrFun hsum j
      have h₂ := congrFun hdeq j
      simp only [Pi.add_apply] at h₁
      dsimp [d, e] at h₂
      linarith
  rcases hpatterns with ⟨hdr, hdt, hdk⟩ | ⟨hdr, hdt, hdk⟩
  · right
    apply solve_right
    funext j
    change d j = -e j
    rw [hde j, he j]
    by_cases hjr : j = r
    · subst j
      simp [hdr]
    · by_cases hjt : j = t
      · subst j
        simp [hjr, hdt, Ne.symm hut]
      · by_cases hju : j = u
        · subst j
          simp [hjr, hjt, hdk]
        · simp [hjr, hjt, hju]
  · left
    apply solve_left
    funext j
    rw [hde j, he j]
    by_cases hjr : j = r
    · subst j
      simp [hdr]
    · by_cases hjt : j = t
      · subst j
        simp [hjr, hdt, Ne.symm hut]
      · by_cases hju : j = u
        · subst j
          simp [hjr, hjt, hdk]
        · simp [hjr, hjt, hju]

end

end KiwiLean.S0696
