module

public import KiwiLean.S0410.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace KiwiLean.S0410

def unitProfile (d q : ℕ) : ℕ := if q ≤ d then 1 else 0

def intermediate (h : ℕ → ℕ) (i b : ℕ) : ℕ → ℕ :=
  fun q => if q = i then b else h q

def IntervalProperty (n : ℕ) : Prop :=
  ∀ (h h' : ℕ → ℕ) (i b : ℕ), PureO (n:=n) h → PureO (n:=n) h' →
    (∀ q, q ≠ i → h q = h' q) → h i ≤ b → b ≤ h' i →
    PureO (n:=n) (intermediate h i b)

theorem totalDegree_one (a : Fin 1 → ℕ) : totalDegree a = a 0 := by
  simp [totalDegree]

theorem divides_one_iff {a b : Fin 1 → ℕ} : Divides a b ↔ a 0 ≤ b 0 := by
  constructor
  · intro h
    exact h 0
  · intro h i
    fin_cases i
    exact h

theorem exp_one_apply {q : ℕ} (a : Exp 1 q) : a.val 0 = q := by
  have h := a.property
  change totalDegree a.val = q at h
  rwa [totalDegree_one] at h

theorem card_exp_one (q : ℕ) : Fintype.card (Exp 1 q) = 1 := by
  classical
  rw [Fintype.card_eq_one_iff]
  let a : Exp 1 q := ⟨fun _ => q, by
    change totalDegree (fun _ => q) = q
    simp [totalDegree_one]⟩
  refine ⟨a, ?_⟩
  intro b
  apply Subtype.ext
  funext i
  fin_cases i
  simpa [a] using exp_one_apply b

theorem divisorProfile_one_singleton (d q : ℕ) :
    divisorProfile (n:=1) {fun _ => d} q = unitProfile d q := by
  classical
  unfold divisorProfile unitProfile
  by_cases h : q ≤ d
  · rw [ite_eq_left h]
    have hfilter : (Finset.univ.filter (fun b : Exp 1 q =>
        ∃ a ∈ ({fun _ => d} : Finset (Fin 1 → ℕ)), Divides b.val a)) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro b hb
      refine ⟨fun _ => d, by simp, ?_⟩
      rw [divides_one_iff]
      rw [exp_one_apply b]
      exact h
    rw [hfilter]
    exact card_exp_one q
  · rw [ite_eq_right h]
    have hfilter : (Finset.univ.filter (fun b : Exp 1 q =>
        ∃ a ∈ ({fun _ => d} : Finset (Fin 1 → ℕ)), Divides b.val a)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro b hb
      rintro ⟨a, ha, hdiv⟩
      rw [Finset.mem_singleton] at ha
      subst a
      have hd0 := hdiv 0
      change b.val 0 ≤ d at hd0
      rw [exp_one_apply b] at hd0
      omega
    rw [hfilter]
    simp

theorem pureO_one_iff (h : ℕ → ℕ) :
    PureO (n:=1) h ↔ ∃ d, ∀ q, h q = unitProfile d q := by
  constructor
  · rintro ⟨d, F, hF, hdeg, hprof⟩
    refine ⟨d, ?_⟩
    have hunique : ∀ a ∈ F, a = fun _ => d := by
      intro a ha
      funext i
      have hd := hdeg a ha
      rw [totalDegree_one] at hd
      fin_cases i
      simpa using hd
    have hFeq : F = {fun _ => d} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      obtain ⟨a, ha⟩ := hF
      constructor
      · rwa [← hunique a ha]
      · exact hunique
    subst F
    intro q
    rw [← hprof q]
    exact divisorProfile_one_singleton d q
  · rintro ⟨d, hd⟩
    refine ⟨d, {fun _ => d}, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton] at ha
      subst a
      simp [totalDegree_one]
    · intro q
      rw [hd q]
      exact divisorProfile_one_singleton d q

theorem intervalProperty_one : IntervalProperty 1 := by
  intro h h' i b hh hh' heq hlo hhi
  obtain ⟨d, hd⟩ := (pureO_one_iff h).mp hh
  obtain ⟨e, he⟩ := (pureO_one_iff h').mp hh'
  by_cases hde : d = e
  · subst e
    have hhi' : h' i = h i := by rw [he i, hd i]
    have hb : b = h i := by
      apply le_antisymm
      · rwa [hhi'] at hhi
      · exact hlo
    subst b
    have hinter : intermediate h i (h i) = h := by
      funext q
      by_cases hq : q = i
      · subst q
        simp [intermediate]
      · simp [intermediate, hq]
    rw [hinter]
    exact hh
  · have hle : d ≤ e := by
      by_contra! hel
      have hhd : h d = 1 := by
        rw [hd d]
        simp [unitProfile]
      have hhed : h' d = 0 := by
        rw [he d]
        simp [unitProfile, not_le_of_gt hel]
      by_cases hdi : d = i
      · subst i
        rw [hhd] at hlo
        rw [hhed] at hhi
        omega
      · have hq := heq d hdi
        rw [hhd, hhed] at hq
        omega
    have hlt : d < e := lt_of_le_of_ne hle hde
    have hei : e = i := by
      by_contra hnei
      have hq := heq e hnei
      have hhe : h e = 0 := by
        rw [hd e]
        simp [unitProfile, not_le_of_gt hlt]
      have hhe' : h' e = 1 := by
        rw [he e]
        simp [unitProfile]
      rw [hhe, hhe'] at hq
      omega
    have heap : e = d + 1 := by
      by_contra hne
      have hlt' : d + 1 < e := by omega
      have hqne : d + 1 ≠ i := by
        rw [← hei]
        omega
      have hq := heq (d + 1) hqne
      have h₁ : h (d + 1) = 0 := by
        rw [hd (d + 1)]
        simp [unitProfile, show ¬d + 1 ≤ d by omega]
      have h₂ : h' (d + 1) = 1 := by
        rw [he (d + 1)]
        simp [unitProfile, show d + 1 ≤ e by omega]
      rw [h₁, h₂] at hq
      omega
    have h₁ : h (d + 1) = 0 := by
      rw [hd (d + 1)]
      simp [unitProfile, show ¬d + 1 ≤ d by omega]
    have h₂ : h' (d + 1) = 1 := by
      rw [he (d + 1)]
      simp [unitProfile, show d + 1 ≤ e by omega]
    subst i
    subst e
    rw [h₁] at hlo
    rw [h₂] at hhi
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl
    · have hinter : intermediate h (d + 1) 0 = h := by
        funext q
        by_cases hq : q = d + 1
        · subst q
          simp [intermediate, h₁]
        · simp [intermediate, hq]
      rw [hinter]
      exact hh
    · have hinter : intermediate h (d + 1) 1 = h' := by
        funext q
        by_cases hq : q = d + 1
        · subst q
          simp [intermediate, h₂]
        · simp only [intermediate, ite_eq_right hq]
          exact heq q hq
      rw [hinter]
      exact hh'

end KiwiLean.S0410
