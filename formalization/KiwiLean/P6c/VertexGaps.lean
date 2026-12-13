import KiwiLean.P6c.SectorSum
import KiwiLean.P6c.IntermediateEndpoint
import KiwiLean.P6c.EndpointArithmetic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace KiwiLean.P6c.Global
open Finset Filter Topology

abbrev Gaps (r s : ℕ) :=
  {g : Fin (r-s+1) → Fin (s+1) // ∑ j, (g j).val = s}

def initialRun : List Bool → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: w => initialRun w + 1

private def word : (k : ℕ) → (Fin (k+1) → ℕ) → List Bool
  | 0, g => List.replicate (g 0) true
  | k+1, g => List.replicate (g 0) true ++ false :: word k (fun i ↦ g i.succ)

private theorem run_block (n : ℕ) (w : List Bool) :
    initialRun (List.replicate n true ++ w) = initialRun w + n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, initialRun, ih, Nat.add_assoc]

private theorem run_word (k : ℕ) (g : Fin (k+1) → ℕ) :
    initialRun (word k g) = g 0 := by
  cases k with
  | zero => simpa [word, initialRun] using run_block (g 0) []
  | succ k => simp only [word, run_block, initialRun, zero_add]

private theorem word_inj (k : ℕ) : Function.Injective (word k) := by
  induction k with
  | zero =>
    intro g h e
    have H := congrArg initialRun e
    rw [run_word, run_word] at H
    funext i
    rwa [show i = (0 : Fin (0+1)) from Fin.ext (by simp)]
  | succ k ih =>
    intro g h e
    have H := congrArg initialRun e
    rw [run_word, run_word] at H
    rw [word, word, H] at e
    have E := ih (List.cons.inj (List.append_cancel_left e)).2
    funext i
    refine Fin.cases H (fun j ↦ ?_) i
    exact congrFun E j

private theorem word_onto (w : List Bool) (k : ℕ) (hk : w.count false = k) :
    ∃ g, word k g = w := by
  induction w generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk.symm
    subst k
    exact ⟨fun _ ↦ 0, rfl⟩
  | cons b w ih =>
    cases b with
    | false =>
      have : k = w.count false + 1 := by simpa [List.count_cons] using hk.symm
      rw [this]
      obtain ⟨g, hg⟩ := ih _ rfl
      refine ⟨Fin.cons 0 g, ?_⟩
      simp only [word, Fin.cons_zero, Fin.cons_succ, List.replicate_zero,
        List.nil_append, hg]
    | true =>
      obtain ⟨g, hg⟩ := ih k (by simpa [List.count_cons] using hk)
      refine ⟨Fin.cons (g 0 + 1) (fun i ↦ g i.succ), ?_⟩
      rw [← hg]
      cases k <;> simp only [word, Fin.cons_zero, Fin.cons_succ, List.replicate_succ,
        List.cons_append]

private theorem word_counts (k : ℕ) (g : Fin (k+1) → ℕ) :
    (word k g).count true = ∑ i, g i ∧ (word k g).count false = k := by
  have H (n : ℕ) : (List.replicate n true).count true = n ∧
      (List.replicate n true).count false = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih.1, ih.2]
  induction k with
  | zero => simpa [word, Fin.sum_univ_one] using H (g 0)
  | succ k ih =>
    specialize ih (fun i ↦ g i.succ)
    rw [word, Fin.sum_univ_succ]
    simp [List.count_append, (H (g 0)).1, (H (g 0)).2, ih.1, ih.2]

variable {r s : ℕ}

def gapWord (g : Gaps r s) : List Bool := word (r-s) (fun i ↦ (g.val i).val)

theorem gapWord_inj : Function.Injective (gapWord (r := r) (s := s)) := by
  intro g h e
  have H : (fun i ↦ (g.val i).val) = (fun i ↦ (h.val i).val) := word_inj (r-s) e
  exact Subtype.ext (funext fun i ↦ Fin.ext (congrFun H i))

theorem gapWord_onto (w : List Bool) (ht : w.count true = s) (hf : w.count false = r-s) :
    ∃ g : Gaps r s, gapWord g = w := by
  obtain ⟨g, hg⟩ := word_onto w _ hf
  have hsum : ∑ i, g i = s := (word_counts _ g).1.symm.trans (by rw [hg, ht])
  have hl (i) : g i ≤ s := (Finset.single_le_sum
    (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le
  exact ⟨⟨fun i ↦ ⟨g i, Nat.lt_succ_of_le (hl i)⟩, hsum⟩, hg⟩

private theorem count_true {n : ℕ} (f : Fin n → Bool) :
    (List.ofFn f).count true = ∑ i, (if f i then 1 else 0 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, ih]
    cases f 0 <;> simp [Nat.add_comm]

private theorem count_both (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp <;> omega

abbrev SigmaR (r : ℕ) := Equiv.Perm (Fin r)

def pattern (good : Fin r → Bool) (σ : SigmaR r) := List.ofFn (fun i ↦ good (σ i))

private theorem pattern_counts (good : Fin r → Bool)
    (hc : ∑ i, (if good i then 1 else 0 : ℕ) = s) (σ : SigmaR r) :
    (pattern good σ).count true = s ∧ (pattern good σ).count false = r-s := by
  have ht : (pattern good σ).count true = s :=
    (count_true _).trans ((Equiv.sum_comp σ (fun i ↦ if good i then 1 else 0)).trans hc)
  have H := count_both (pattern good σ)
  rw [ht, pattern, List.length_ofFn] at H
  exact ⟨ht, by unfold pattern; omega⟩

open Relator in
private theorem pattern_onto (good : Fin r → Bool)
    (hc : ∑ i, (if good i then 1 else 0 : ℕ) = s) (g : Gaps r s) :
    ∃ σ : SigmaR r, pattern good σ = gapWord g := by
  let L := List.ofFn (id : Fin r → Fin r)
  have Hp : (gapWord g).Perm (L.map good) := by
    have H := pattern_counts good hc (Equiv.refl _)
    have G := word_counts (r-s) (fun i ↦ (g.val i).val)
    rw [List.perm_iff_count]
    have Hmap : L.map good = pattern good (Equiv.refl _) := by
      unfold L
      rw [List.map_ofFn]
      rfl
    rw [Hmap]
    intro b
    cases b
    · exact G.2.trans H.2.symm
    · exact G.1.trans (g.property.trans H.1.symm)
  have Hlift : ∃ w, gapWord g = List.map good w ∧ w.Perm L := by
    change Relation.Comp (fun a b ↦ a = List.map good b) List.Perm (gapWord g) L
    rw [List.eq_map_comp_perm]
    exact Hp
  obtain ⟨w, hw, hwL⟩ := Hlift
  have hn : w.Nodup := hwL.symm.nodup (List.nodup_ofFn_ofInjective Function.injective_id)
  have hlen : w.length = r := hwL.length_eq.trans List.length_ofFn
  let f : Fin r → Fin r := fun i ↦ w.get (Fin.cast hlen.symm i)
  have hf : Function.Injective f := hn.injective_get.comp (finCongr hlen.symm).injective
  let σ : SigmaR r := Equiv.ofBijective f hf.bijective_of_finite
  refine ⟨σ, ?_⟩
  change List.ofFn (fun i ↦ good (f i)) = _
  rw [List.ofFn_comp', hw]
  have hwf : w = List.ofFn f := (List.ofFn_get w).symm.trans (List.ofFn_congr hlen w.get)
  exact congrArg (List.map good) hwf.symm

abbrev ColorPerm (good : Fin r → Bool) := {τ : SigmaR r // ∀ i, good (τ i) = good i}

/-- Coordinates of a permutation: a gap vector and a permutation of labels
within the two colours. The latter type is independent of the gap vector. -/
theorem gap_coordinates (good : Fin r → Bool)
    (hc : ∑ i, (if good i then 1 else 0 : ℕ) = s) :
    ∃ E : Gaps r s × ColorPerm good ≃ SigmaR r,
      ∀ z, pattern good (E z) = gapWord z.1 := by
  classical
  choose base hb using pattern_onto good hc
  let f (z : Gaps r s × ColorPerm good) : SigmaR r := (base z.1).trans z.2.val
  have hf (z) : pattern good (f z) = gapWord z.1 := by
    rw [← hb z.1]
    unfold pattern
    congr 1
    funext i
    exact z.2.property _
  have hi : Function.Injective f := by
    rintro ⟨g, a⟩ ⟨h, b⟩ H
    have e := (hf (g,a)).symm.trans ((congrArg (pattern good) H).trans (hf (h,b)))
    have e' : g = h := gapWord_inj e
    subst h
    refine Prod.ext rfl (Subtype.ext ?_)
    apply Equiv.ext
    intro i
    obtain ⟨j, rfl⟩ := (base g).surjective i
    exact DFunLike.congr_fun H j
  have hu : Function.Surjective f := by
    intro σ
    obtain ⟨ht,hf'⟩ := pattern_counts good hc σ
    obtain ⟨g,hg⟩ := gapWord_onto (r := r) (s := s) _ ht hf'
    have h := List.ofFn_injective ((hb g).trans hg)
    let τ := (base g).symm.trans σ
    have hτ (i : Fin r) : good (τ i) = good i := by
      change good (σ ((base g).symm i)) = good i
      simpa using (congrFun h ((base g).symm i)).symm
    refine ⟨(g, ⟨τ,hτ⟩), ?_⟩
    ext i
    simp [f, τ]
  exact ⟨Equiv.ofBijective f ⟨hi,hu⟩, hf⟩

theorem uniform_initial_run (good : Fin r → Bool)
    (hc : ∑ i, (if good i then 1 else 0 : ℕ) = s) (F : ℕ → ℝ) :
    (∑ σ : SigmaR r, F (initialRun (pattern good σ))) / (r.factorial : ℝ) =
    (∑ g : Gaps r s, F (g.val 0).val) / Fintype.card (Gaps r s) := by
  classical
  obtain ⟨E,hE⟩ := gap_coordinates good hc
  let _ : Nonempty (ColorPerm good) := ⟨⟨Equiv.refl _, fun _ ↦ rfl⟩⟩
  have hK : (Fintype.card (ColorPerm good) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcard : Fintype.card (Gaps r s) * Fintype.card (ColorPerm good) = r.factorial := by
    simpa only [SigmaR, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] using
      Fintype.card_congr E
  have hrun (z) : initialRun (pattern good (E z)) = (z.1.val 0).val := by
    rw [hE]
    exact run_word _ _
  rw [← Equiv.sum_comp E (fun σ ↦ F (initialRun (pattern good σ))), ← hcard,
    Nat.cast_mul, Fintype.sum_prod_type]
  simp only [hrun, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_comm (Fintype.card (Gaps r s) : ℝ), mul_div_mul_left _ _ hK]

#print axioms gap_coordinates
#print axioms uniform_initial_run

def vertexValue (r s : ℕ) (D : ℝ) : ℝ :=
  (∑ g : Gaps r s, (1-D/(s:ℝ))⁻¹ ^ (g.val 0).val) / Fintype.card (Gaps r s)

private theorem gaps_ne (r s : ℕ) : Nonempty (Gaps r s) := by
  let g (i : Fin (r-s+1)) : Fin (s+1) :=
    if i = 0 then ⟨s, Nat.lt_succ_self _⟩ else 0
  refine ⟨⟨g, ?_⟩⟩
  rw [Finset.sum_eq_single (0 : Fin (r-s+1))]
  · simp [g]
  · intro j _ hj
    simp [g,hj]
  · simp

theorem vertexValue_one (r : ℕ) (hr : 1 ≤ r) (D : ℝ) (hD : D < 1) :
    vertexValue r 1 D = 1 + D / ((r:ℝ)*(1-D)) := by
  let _ : Nonempty (Gaps r 1) := gaps_ne _ _
  have hn : (Fintype.card (Gaps r 1) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : (∑ g : Gaps r 1, ((g.val 0).val : ℝ)) / Fintype.card (Gaps r 1) =
      1 / (r:ℝ) := by
    have H := weakComposition_mean 1 (0 : Fin (r-1+1))
    have hcard : Fintype.card (Fin (r-1+1)) = r := by rw [Fintype.card_fin]; omega
    change (∑ g : Gaps r 1, ((g.val 0).val : ℝ)) / Fintype.card (Gaps r 1) =
      (↑(1:ℕ) : ℝ) / Fintype.card (Fin (r-1+1)) at H
    rw [hcard, Nat.cast_one] at H
    exact H
  have hlin (g : Gaps r 1) : (1-D/(↑(1:ℕ):ℝ))⁻¹ ^ (g.val 0).val =
      1 + ((g.val 0).val:ℝ) * ((1-D)⁻¹-1) := by
    have hh := (g.val 0).isLt
    have he : (g.val 0).val = 0 ∨ (g.val 0).val = 1 := by omega
    rcases he with e | e <;> simp [e]
  unfold vertexValue
  simp_rw [hlin]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.sum_mul, add_div, div_self hn, mul_div_right_comm, hm]
  have hrR : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hD' : 1-D ≠ 0 := (sub_pos.mpr hD).ne'
  field_simp
  ring

theorem vertexValue_last (r : ℕ) (D : ℝ) :
    vertexValue r r D = (1-D/(r:ℝ))⁻¹ ^ r := by
  let _ : Nonempty (Gaps r r) := gaps_ne _ _
  have hn : (Fintype.card (Gaps r r) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have H (g : Gaps r r) : (g.val 0).val = r := by
    have h := g.property
    rw [Finset.sum_eq_single (0 : Fin (r-r+1))] at h
    · exact h
    · intro i _ hi
      have hi' := i.isLt
      exact False.elim (hi (Fin.ext (by simp; omega)))
    · simp
  unfold vertexValue
  simp_rw [H]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn]

theorem vertexValue_lt_last (r s : ℕ) (hs : 2 ≤ s) (hsr : s < r)
    (D : ℝ) (hD : 0 < D) (hD' : D < 1) :
    vertexValue r s D < vertexValue r r D := by
  rw [vertexValue_last]
  exact weakComposition_intermediate_loses D hD hD' s r hs hsr

theorem vertexValue_ne (r : ℕ) (hr : 2 ≤ r) (D : ℚ) (hD : 0 < D) (hD' : D < 1) :
    vertexValue r 1 D ≠ vertexValue r r D := by
  rw [vertexValue_one r (by omega) _ (by exact_mod_cast hD'), vertexValue_last]
  exact_mod_cast rational_endpoint_no_tie r hr D hD hD'

#print axioms vertexValue_one
#print axioms vertexValue_last
#print axioms vertexValue_lt_last
#print axioms vertexValue_ne

end KiwiLean.P6c.Global
end
