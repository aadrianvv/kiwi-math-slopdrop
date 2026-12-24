module

public import KiwiLean.S0282.Sign
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

abbrev SignSource (d : ℕ) := (Fin d → ℤ) × (Fin d → ℤ) × (Sign d × Sign d)

def sourceMap {d : ℕ} (p : SignSource d) : (Fin d → ℤ) × (Fin d → ℤ) :=
  (applySign p.2.2.1 p.1, applySign p.2.2.2 p.2.1)

def sourceSet {d : ℕ} (E : Finset (Fin d → ℤ)) : Finset (SignSource d) :=
  E ×ˢ (E ×ˢ signPairs d)

def badPair {d : ℕ} (w : ℕ) (q : (Fin d → ℤ) × (Fin d → ℤ)) : Prop :=
  (w : ℤ) < |2 * inner q.1 q.2|

def sourceBad {d : ℕ} (E : Finset (Fin d → ℤ)) (w : ℕ) : Finset (SignSource d) := by
  classical
  exact (sourceSet E).filter fun p ↦ badPair w (sourceMap p)

def sphereBad {d : ℕ} (E : Finset (Fin d → ℤ)) (w : ℕ) :
    Finset ((Fin d → ℤ) × (Fin d → ℤ)) := by
  classical
  exact (E ×ˢ E).filter (badPair w)

lemma card_sourceBad {d : ℕ} (E : Finset (Fin d → ℤ)) (w : ℕ) :
    (sourceBad E w).card = ∑ x ∈ E, ∑ y ∈ E, (signBad w x y).card := by
  classical
  rw [sourceBad, Finset.card_filter]
  simp_rw [signBad, Finset.card_filter]
  simp only [sourceSet, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro s _
  rfl

lemma card_sourceBad_eq_sphereBad_mul_signPairs {d : ℕ}
    (E : Finset (Fin d → ℤ)) (hE : ∀ x ∈ E, ∀ σ, applySign σ x ∈ E) (w : ℕ) :
    (sourceBad E w).card = (sphereBad E w).card * (signPairs d).card := by
  classical
  have hmaps : Set.MapsTo sourceMap (sourceBad E w : Set (SignSource d))
      (sphereBad E w : Set ((Fin d → ℤ) × (Fin d → ℤ))) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpSource := Finset.mem_product.mp hp'.1
    have hpRest := Finset.mem_product.mp hpSource.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hp'.2⟩
    · exact hE _ hpSource.1 _
    · exact hE _ hpRest.1 _
  have hfiber : ∀ q ∈ sphereBad E w,
      ((sourceBad E w).filter fun p ↦ sourceMap p = q).card = (signPairs d).card := by
    intro q hq
    rcases q with ⟨u, v⟩
    have hqE := (Finset.mem_filter.mp hq).1
    have hu : u ∈ E := (Finset.mem_product.mp hqE).1
    have hv : v ∈ E := (Finset.mem_product.mp hqE).2
    have hbad : badPair w (u, v) := (Finset.mem_filter.mp hq).2
    apply Finset.card_bij (fun p _ ↦ p.2.2)
    · intro p hp
      have hpSource := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact (Finset.mem_product.mp (Finset.mem_product.mp hpSource).2).2
    · intro p hp q' hq' hsign
      rcases p with ⟨x, y, σ, τ⟩
      rcases q' with ⟨x', y', σ', τ'⟩
      cases hsign
      have hmap := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq').2.symm
      have hx0 := congrArg Prod.fst hmap
      have hy0 := congrArg Prod.snd hmap
      dsimp [sourceMap] at hx0 hy0
      have hx : x = x' := by
        have h := congrArg (applySign σ) hx0
        simpa only [applySign_involutive] using h
      have hy : y = y' := by
        have h := congrArg (applySign τ) hy0
        simpa only [applySign_involutive] using h
      cases hx
      cases hy
      rfl
    · intro s _
      rcases s with ⟨σ, τ⟩
      refine ⟨(applySign σ u, applySign τ v, (σ, τ)), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨?_, ?_⟩
          · apply Finset.mem_product.mpr
            refine ⟨hE _ hu σ, ?_⟩
            apply Finset.mem_product.mpr
            exact ⟨hE _ hv τ, by simp [signPairs]⟩
          · dsimp [sourceMap, badPair]
            rw [applySign_involutive, applySign_involutive]
            exact hbad
        · apply Prod.ext
          · exact applySign_involutive σ u
          · exact applySign_involutive τ v
      · rfl
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hcard]
  calc
    _ = ∑ _q ∈ sphereBad E w, (signPairs d).card := by
      apply Finset.sum_congr rfl
      intro q hq
      exact hfiber q hq
    _ = (sphereBad E w).card * (signPairs d).card := by simp

lemma card_sourceBad_mul_w_sq_le {m d R : ℕ} (w : ℕ) :
    ((sourceBad (sphere m d R) w).card : ℝ) * (w : ℝ) ^ 2 ≤
      ((sphere m d R).card : ℝ) ^ 2 *
        (4 * (2 ^ d : ℝ) * (2 ^ d : ℝ) * (d : ℝ) * (m : ℝ) ^ 4) := by
  classical
  let E := sphere m d R
  let C : ℝ := 4 * (2 ^ d : ℝ) * (2 ^ d : ℝ) * (d : ℝ) * (m : ℝ) ^ 4
  have hlocal : ∀ x ∈ E, ∀ y ∈ E, (signBad w x y).card * (w : ℝ) ^ 2 ≤ C := by
    intro x hx y hy
    exact card_signBad_mul_w_sq_le_box (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1 w
  have hsum : ((sourceBad E w).card : ℝ) * (w : ℝ) ^ 2 ≤ (E.card : ℝ) ^ 2 * C := by
    rw [card_sourceBad]
    push_cast
    simp_rw [Finset.sum_mul]
    calc
      _ ≤ ∑ x ∈ E, ∑ _y ∈ E, C := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        exact hlocal x hx y hy
      _ = (E.card : ℝ) ^ 2 * C := by
        simp [nsmul_eq_mul]
        ring
  exact hsum

lemma card_sphereBad_le {m d R : ℕ} {w : ℕ} (hw : 0 < w) :
    ((sphereBad (sphere m d R) w).card : ℝ) ≤
      ((sphere m d R).card : ℝ) ^ 2 *
        (4 * (d : ℝ) * (m : ℝ) ^ 4 / (w : ℝ) ^ 2) := by
  classical
  let E := sphere m d R
  have hsign : 0 < (signPairs d).card := by
    rw [card_signPairs]
    positivity
  have hsignReal : (0 : ℝ) < (signPairs d).card := by exact_mod_cast hsign
  have hwReal : (0 : ℝ) < (w : ℝ) ^ 2 := by positivity
  have hupper := card_sourceBad_mul_w_sq_le (m := m) (d := d) (R := R) w
  have hfiber := card_sourceBad_eq_sphereBad_mul_signPairs E
    (by intro x hx σ; exact applySign_mem_sphere hx σ) w
  have hcancel : ((sphereBad E w).card : ℝ) * (w : ℝ) ^ 2 ≤
      (E.card : ℝ) ^ 2 * (4 * (d : ℝ) * (m : ℝ) ^ 4) := by
    apply (mul_le_mul_iff_left₀ hsignReal).mp
    calc
      (((sphereBad E w).card : ℝ) * (w : ℝ) ^ 2) * (signPairs d).card =
          ((sourceBad E w).card : ℝ) * (w : ℝ) ^ 2 := by
        rw [hfiber, Nat.cast_mul]
        ring
      _ ≤ (E.card : ℝ) ^ 2 *
          (4 * (2 ^ d : ℝ) * (2 ^ d : ℝ) * (d : ℝ) * (m : ℝ) ^ 4) := hupper
      _ = ((E.card : ℝ) ^ 2 * (4 * (d : ℝ) * (m : ℝ) ^ 4)) * (signPairs d).card := by
        rw [card_signPairs]
        push_cast
        ring
  have hfinal : ((sphereBad E w).card : ℝ) ≤
      ((E.card : ℝ) ^ 2 * (4 * (d : ℝ) * (m : ℝ) ^ 4)) / (w : ℝ) ^ 2 :=
    (le_div_iff₀ hwReal).2 hcancel
  convert hfinal using 1
  all_goals ring

end

end KiwiLean.S0282
