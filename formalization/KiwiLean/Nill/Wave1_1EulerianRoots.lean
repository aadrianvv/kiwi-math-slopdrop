import Mathlib.Algebra.Polynomial.FieldDivision
import KiwiLean.Nill.Wave1_1EulerianRolle
import Mathlib.Data.Finset.Sort

open Polynomial Set
open scoped Polynomial
namespace KiwiLean.Wave1_1

theorem eulerian_natDegree (d : ℕ) : (shiftedEulerian d).natDegree = d :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => eulerian_coeff_above d k hk))
    (by rw [eulerian_leading_coeff]; norm_num)

theorem eulerian_ne_zero (d : ℕ) : shiftedEulerian d ≠ 0 := by
  intro h
  have h' := eulerian_leading_coeff d
  rw [h, coeff_zero] at h'
  norm_num at h'

theorem eulerian_distinct_roots (d : ℕ) (hd : 0 < d) :
    ∃ s : Finset ℝ, s.card = d ∧ 0 ∈ s ∧
      ∀ x ∈ s, x ≤ 0 ∧ (shiftedEulerian d).eval x = 0 := by
  classical
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst d
      exact ⟨{0}, by simp, by simp, by simp [shiftedEulerian]⟩
    obtain ⟨s, hs, hs0, hsroot⟩ := ih (by omega)
    let ψ (x : ℝ) := x/(x-1)
    have hψ0 (x : ℝ) (hx : x ≤ 0) : 0 ≤ ψ x :=
      div_nonneg_iff.mpr (Or.inr ⟨hx, by linarith⟩)
    have hψ1 (x : ℝ) (hx : x ≤ 0) : ψ x < 1 := by
      dsimp [ψ]
      exact (div_lt_iff_of_neg (by linarith)).mpr (by linarith)
    have hψinv (x : ℝ) (hx : x ≤ 0) : -ψ x/(1-ψ x) = x := by
      dsimp [ψ]
      have h₁ : x-1 ≠ 0 := by linarith
      have h₂ : 1-x ≠ 0 := by linarith
      have h₃ : 1 - x / (x-1) = 1 / (1-x) := by field_simp [h₁, h₂]; ring
      rw [h₃]
      field_simp [h₁, h₂]
      ring
    have hψinj : Set.InjOn ψ (↑s : Set ℝ) := by
      intro x hx y hy he
      rw [← hψinv x (hsroot x hx).1, ← hψinv y (hsroot y hy).1, he]
    let t := insert (1 : ℝ) (s.image ψ)
    have htCard : t.card = d+1 := by
      have hn : (1 : ℝ) ∉ s.image ψ := by
        rintro h
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
        exact (hψ1 x (hsroot x hx).1).ne he
      simp [t, Finset.card_insert_of_notMem hn, Finset.card_image_of_injOn hψinj, hs]
    have htRange (z : ℝ) (hz : z ∈ t) : z ∈ Icc (0 : ℝ) 1 := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨zero_le_one, le_rfl⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨hψ0 x (hsroot x hx).1, (hψ1 x (hsroot x hx).1).le⟩
    let G := eulerianCompactify d (shiftedEulerian d)
    have hGt (z : ℝ) (hz : z ∈ t) : G z = 0 := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp [G, eulerianCompactify]
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        dsimp [G]
        rw [eulerianCompactify_eval (eulerian_natDegree d).le (hψ1 x (hsroot x hx).1).ne,
          hψinv x (hsroot x hx).1, (hsroot x hx).2, zero_mul]
    let e := t.orderEmbOfFin htCard
    have hex (i : Fin d) : ∃ y ∈ Ioo (e i.castSucc) (e i.succ), deriv G y = 0 := by
      have hlt : e i.castSucc < e i.succ := e.strictMono (Fin.castSucc_lt_succ)
      exact exists_deriv_eq_zero hlt (eulerianCompactify_continuous _ _).continuousOn
        ((hGt _ (t.orderEmbOfFin_mem htCard _)).trans (hGt _ (t.orderEmbOfFin_mem htCard _)).symm)
    choose y hy hy' using hex
    have hyRange (i : Fin d) : y i ∈ Ioo (0 : ℝ) 1 :=
      ⟨(htRange _ (t.orderEmbOfFin_mem htCard _)).1.trans_lt (hy i).1,
        (hy i).2.trans_le (htRange _ (t.orderEmbOfFin_mem htCard _)).2⟩
    have hyMono : StrictMono y := by
      intro i j hij
      have hj : i.succ ≤ j.castSucc := by
        change i.val+1 ≤ j.val
        exact hij
      exact (hy i).2.trans_le (e.monotone hj) |>.trans (hy j).1
    let x (i : Fin d) : ℝ := -y i/(1-y i)
    have hxneg (i : Fin d) : x i < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (hyRange i).1)
      (sub_pos.mpr (hyRange i).2)
    have hxinj : Function.Injective x := by
      intro i j h
      have hi : 1-y i ≠ 0 := sub_ne_zero.mpr (hyRange i).2.ne'
      have hj : 1-y j ≠ 0 := sub_ne_zero.mpr (hyRange j).2.ne'
      dsimp [x] at h
      apply hyMono.injective
      have he := (div_eq_div_iff hi hj).mp h
      nlinarith
    have hxroot (i : Fin d) : (shiftedEulerian (d+1)).eval (x i) = 0 := by
      have H := eulerianCompactify_deriv_zero (eulerian_natDegree d).le (hyRange i).2 (hy' i)
      change ((d : ℝ)+1) * (shiftedEulerian d).eval (x i) +
        (1-x i) * (shiftedEulerian d).derivative.eval (x i) = 0 at H
      simp only [shiftedEulerian, eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one]
      linear_combination x i * H
    let S := insert 0 (Finset.univ.image x)
    have hSn : (0 : ℝ) ∉ Finset.univ.image x := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact (hxneg i).ne hi
    refine ⟨S, by simp [S, Finset.card_insert_of_notMem hSn, Finset.card_image_of_injective _ hxinj],
      Finset.mem_insert_self _ _, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · refine ⟨le_rfl, ?_⟩
      simp [shiftedEulerian]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(hxneg i).le, hxroot i⟩


/-- The full root multiset has the exact degree, no repetitions, and no
positive root. Zero occurs, so all other roots are strictly negative. -/
theorem eulerian_roots_exact (d : ℕ) (hd : 0 < d) :
    (shiftedEulerian d).roots.card = d ∧ (shiftedEulerian d).roots.Nodup ∧
      0 ∈ (shiftedEulerian d).roots ∧
      ∀ x ∈ (shiftedEulerian d).roots, x ≤ 0 := by
  classical
  obtain ⟨s, hs, h0, hroot⟩ := eulerian_distinct_roots d hd
  have hle : s.val ≤ (shiftedEulerian d).roots := by
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases hx : x ∈ s
    · have h₁ : s.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp s.nodup x
      have h₂ : 0 < (shiftedEulerian d).roots.count x :=
        Multiset.count_pos.mpr ((mem_roots (eulerian_ne_zero d)).mpr (hroot x hx).2)
      omega
    · rw [Multiset.count_eq_zero.mpr (show x ∉ s.val from hx)]
      exact Nat.zero_le _
  have hcard : (shiftedEulerian d).roots.card ≤ s.val.card := by
    simpa only [← Finset.card_def, hs, eulerian_natDegree] using card_roots' (shiftedEulerian d)
  have he := Multiset.eq_of_le_of_card_le hle hcard
  rw [← he]
  exact ⟨hs, s.nodup, h0, fun x hx => (hroot x hx).1⟩

theorem eulerian_derivative_ne_zero_at_root (d : ℕ) (hd : 0 < d)
    {x : ℝ} (hx : (shiftedEulerian d).eval x = 0) :
    (shiftedEulerian d).derivative.eval x ≠ 0 := by
  intro h
  have hn := (eulerian_roots_exact d hd).2.1
  have hcount := Multiset.nodup_iff_count_le_one.mp hn x
  rw [count_roots] at hcount
  have H : 1 < (shiftedEulerian d).rootMultiplicity x := (one_lt_rootMultiplicity_iff_isRoot_iterate_derivative (eulerian_ne_zero d)).mpr ?_
  · omega
  · intro m hm
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact hx
    · simpa only [Function.iterate_one, Polynomial.IsRoot] using h

#print axioms eulerian_distinct_roots
#print axioms eulerian_roots_exact
#print axioms eulerian_derivative_ne_zero_at_root
end KiwiLean.Wave1_1


