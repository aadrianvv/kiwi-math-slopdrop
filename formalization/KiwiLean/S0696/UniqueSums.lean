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

end

end KiwiLean.S0696
