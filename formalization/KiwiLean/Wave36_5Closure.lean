import KiwiLean.Wave36_5Sharp

namespace KiwiLean.Wave36_5Closure

open Finset
open KiwiLean.Wave36_5Induction KiwiLean.Wave36_5Kendall KiwiLean.Wave36_5Metric
open KiwiLean.Wave36_5Orbit KiwiLean.Wave36_5Sharp KiwiLean.Wave36_5Similarity

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def expansionRatio {n : ℕ} (f : P n → E) (pq : P n × P n) : ℝ :=
  if pq.1 = pq.2 then 0 else ‖f pq.2 - f pq.1‖ / ((swapGraph n).dist pq.1 pq.2 : ℝ)

noncomputable def contractionRatio {n : ℕ} (f : P n → E) (pq : P n × P n) : ℝ :=
  if pq.1 = pq.2 then 0 else ((swapGraph n).dist pq.1 pq.2 : ℝ) / ‖f pq.2 - f pq.1‖

noncomputable def expansion {n : ℕ} (f : P n → E) : ℝ :=
  univ.sup' univ_nonempty (expansionRatio f)

noncomputable def contraction {n : ℕ} (f : P n → E) : ℝ :=
  univ.sup' univ_nonempty (contractionRatio f)

noncomputable def distortion {n : ℕ} (f : P n → E) : ℝ :=
  expansion f * contraction f

theorem expansionRatio_le_expansion {n : ℕ} (f : P n → E) (pq : P n × P n) :
    expansionRatio f pq ≤ expansion f := by
  exact Finset.le_sup' (expansionRatio f) (mem_univ pq)

theorem contractionRatio_le_contraction {n : ℕ} (f : P n → E) (pq : P n × P n) :
    contractionRatio f pq ≤ contraction f := by
  exact Finset.le_sup' (contractionRatio f) (mem_univ pq)

theorem expansion_le {n : ℕ} (f : P n → E) {B : ℝ}
    (h : ∀ pq, expansionRatio f pq ≤ B) : expansion f ≤ B := by
  exact Finset.sup'_le univ_nonempty _ (fun pq _ => h pq)

theorem contraction_le {n : ℕ} (f : P n → E) {B : ℝ}
    (h : ∀ pq, contractionRatio f pq ≤ B) : contraction f ≤ B := by
  exact Finset.sup'_le univ_nonempty _ (fun pq _ => h pq)

theorem expansion_nonneg {n : ℕ} (f : P n → E) : 0 ≤ expansion f := by
  have h := expansionRatio_le_expansion f ((1 : P n), 1)
  simpa [expansionRatio] using h

theorem contraction_nonneg {n : ℕ} (f : P n → E) : 0 ≤ contraction f := by
  have h := contractionRatio_le_contraction f ((1 : P n), 1)
  simpa [contractionRatio] using h

theorem distortion_nonneg {n : ℕ} (f : P n → E) : 0 ≤ distortion f :=
  mul_nonneg (expansion_nonneg f) (contraction_nonneg f)

theorem adjSwap_adj (n : ℕ) (p : P n) (j : Fin n) :
    (swapGraph n).Adj p (p * adjSwap j) := ⟨j, rfl⟩

theorem dist_adjSwap (n : ℕ) (p : P n) (j : Fin n) :
    (swapGraph n).dist p (p * adjSwap j) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (adjSwap_adj n p j)

theorem dist_pos_real {n : ℕ} {p q : P n} (h : p ≠ q) :
    0 < ((swapGraph n).dist p q : ℝ) := by
  exact_mod_cast (swapGraph_connected n).pos_dist_of_ne h

theorem norm_pos_of_injective {n : ℕ} {f : P n → E} (hf : Function.Injective f)
    {p q : P n} (h : p ≠ q) : 0 < ‖f q - f p‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne h.symm))

theorem expansion_pos_of_injective {n : ℕ} (hn : 0 < n) {f : P n → E}
    (hf : Function.Injective f) : 0 < expansion f := by
  let j : Fin n := ⟨0, hn⟩
  have ha := adjSwap_adj n (1 : P n) j
  have hnorm := norm_pos_of_injective hf ha.ne
  have hle : ‖f (1 * adjSwap j) - f 1‖ ≤ expansion f := by
    have h := expansionRatio_le_expansion f ((1 : P n), 1 * adjSwap j)
    simpa only [expansionRatio, ite_eq_right ha.ne, dist_adjSwap, Nat.cast_one, div_one] using h
  exact hnorm.trans_le hle

theorem contraction_pos_of_injective {n : ℕ} (hn : 0 < n) {f : P n → E}
    (hf : Function.Injective f) : 0 < contraction f := by
  let j : Fin n := ⟨0, hn⟩
  have ha := adjSwap_adj n (1 : P n) j
  have hnorm := norm_pos_of_injective hf ha.ne
  have hle : 1 / ‖f (1 * adjSwap j) - f 1‖ ≤ contraction f := by
    have h := contractionRatio_le_contraction f ((1 : P n), 1 * adjSwap j)
    simpa only [contractionRatio, ite_eq_right ha.ne, dist_adjSwap, Nat.cast_one, one_div] using h
  exact (one_div_pos.mpr hnorm).trans_le hle

theorem norm_adjSwap_le_expansion {n : ℕ} (f : P n → E) (p : P n) (j : Fin n) :
    ‖f (p * adjSwap j) - f p‖ ≤ expansion f := by
  have ha := adjSwap_adj n p j
  have h := expansionRatio_le_expansion f (p, p * adjSwap j)
  simpa only [expansionRatio, ite_eq_right ha.ne, dist_adjSwap, Nat.cast_one, div_one] using h

theorem dist_le_contraction_mul {n : ℕ} {f : P n → E} (hf : Function.Injective f)
    (p q : P n) : ((swapGraph n).dist p q : ℝ) ≤ contraction f * ‖f q - f p‖ := by
  by_cases h : p = q
  · subst q
    simp
  have hnorm := norm_pos_of_injective hf h
  have hr := contractionRatio_le_contraction f (p, q)
  simp only [contractionRatio, ite_eq_right h] at hr
  exact (div_le_iff₀ hnorm).mp hr

theorem target_le_distortion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (hn : 0 < n) (f : P n → E) (hf : Function.Injective f) :
    target n ≤ distortion f := by
  let A := expansion f
  let B := contraction f
  have hA : 0 < A := expansion_pos_of_injective hn hf
  have hB : 0 < B := contraction_pos_of_injective hn hf
  have hedgeA : ∀ p : P n, ∀ j : Fin n, ‖f (p * adjSwap j) - f p‖ ≤ A :=
    fun p j => norm_adjSwap_le_expansion f p j
  have hlowerB : ∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ B * ‖f q - f p‖ :=
    fun p q => dist_le_contraction_mul hf p q
  let g : P n → E := fun p => A⁻¹ • f p
  have hgnorm (p q : P n) : ‖g q - g p‖ = A⁻¹ * ‖f q - f p‖ := by
    simp only [g, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA)]
  have hedgeg : ∀ p : P n, ∀ j : Fin n, ‖g (p * adjSwap j) - g p‖ ≤ 1 := by
    intro p j
    rw [hgnorm]
    calc
      A⁻¹ * ‖f (p * adjSwap j) - f p‖ ≤ A⁻¹ * A :=
        mul_le_mul_of_nonneg_left (hedgeA p j) (inv_nonneg.mpr hA.le)
      _ = 1 := inv_mul_cancel₀ hA.ne'
  have hlowerg : ∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤
      (A * B) * ‖g q - g p‖ := by
    intro p q
    rw [hgnorm]
    calc
      ((swapGraph n).dist p q : ℝ) ≤ B * ‖f q - f p‖ := hlowerB p q
      _ = (A * B) * (A⁻¹ * ‖f q - f p‖) := by field_simp
  have hs := KiwiLean.Wave36_5Lower.sharp_distortion_lower n hn g hedgeg (A * B) hlowerg
  change target n ≤ A * B
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hA.le hB.le)).mp
  change (Real.sqrt (targetSq n)) ^ 2 ≤ (A * B) ^ 2
  rw [Real.sq_sqrt (targetSq_nonneg n)]
  simpa only [targetSq] using hs

theorem normalized_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (normalized (n := n)) := by
  have h := sharp_distortion_and_similarity
    (E := EuclideanSpace ℝ (Fin (n + 1))) n hn
  exact finite_distortion_injective normalized (target n) h.2.1

theorem normalized_expansion (n : ℕ) (hn : 0 < n) :
    expansion (normalized (n := n)) = 1 := by
  have h := sharp_distortion_and_similarity
    (E := EuclideanSpace ℝ (Fin (n + 1))) n hn
  have hlip : ∀ p q : P n, ‖normalized q - normalized p‖ ≤ ((swapGraph n).dist p q : ℝ) :=
    (dist_lipschitz_iff_edge normalized).mpr h.1
  apply le_antisymm
  · apply expansion_le
    rintro ⟨p, q⟩
    by_cases hpq : p = q
    · subst q
      simp [expansionRatio]
    simp only [expansionRatio, ite_eq_right hpq]
    exact (div_le_one₀ (dist_pos_real hpq)).mpr (hlip p q)
  · let j : Fin n := ⟨0, hn⟩
    have ha := adjSwap_adj n (1 : P n) j
    have hr := expansionRatio_le_expansion (normalized (n := n)) ((1 : P n), 1 * adjSwap j)
    have heq : expansionRatio (normalized (n := n)) ((1 : P n), 1 * adjSwap j) = 1 := by
      simp only [expansionRatio, ite_eq_right ha.ne, dist_adjSwap, Nat.cast_one, div_one]
      exact normalized_edge 1 j
    rwa [heq] at hr

theorem normalized_contraction (n : ℕ) (hn : 0 < n) :
    contraction (normalized (n := n)) = target n := by
  have h := sharp_distortion_and_similarity
    (E := EuclideanSpace ℝ (Fin (n + 1))) n hn
  apply le_antisymm
  · apply contraction_le
    rintro ⟨p, q⟩
    by_cases hpq : p = q
    · subst q
      simp only [contractionRatio]
      exact Real.sqrt_nonneg _
    have hnorm := norm_pos_of_injective (normalized_injective n hn) hpq
    simp only [contractionRatio, ite_eq_right hpq]
    exact (div_le_iff₀ hnorm).mpr (h.2.1 p q)
  · have hpq : (1 : P n) ≠ 1 * Fin.revPerm := by
      intro heq
      have hd := exact_reversal_distance n (1 : P n)
      rw [← heq] at hd
      simp [hn.ne'] at hd
    have hnorm := norm_pos_of_injective (normalized_injective n hn) hpq
    have hs : (((swapGraph n).dist (1 : P n) (1 * Fin.revPerm) : ℕ) : ℝ) ^ 2 =
        targetSq n * ‖normalized (1 * Fin.revPerm) - normalized 1‖ ^ 2 :=
      (orbit_worst_pairs n hn hpq).mpr rfl
    have heq : contractionRatio (normalized (n := n)) ((1 : P n), 1 * Fin.revPerm) = target n := by
      simp only [contractionRatio, ite_eq_right hpq]
      apply (sq_eq_sq₀ (div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
      rw [div_pow]
      rw [Real.sq_sqrt (targetSq_nonneg n)]
      exact (div_eq_iff (pow_ne_zero 2 hnorm.ne')).mpr hs
    have hr := contractionRatio_le_contraction (normalized (n := n)) ((1 : P n), 1 * Fin.revPerm)
    rwa [heq] at hr

theorem normalized_distortion (n : ℕ) (hn : 0 < n) :
    distortion (normalized (n := n)) = target n := by
  rw [distortion, normalized_expansion n hn, normalized_contraction n hn, one_mul]

theorem similarity_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (t : E) (s : ℝ) (hs : 0 < s) (Φ : plane n →ₗᵢ[ℝ] E) (p q : P n) :
    ‖(t + s • Φ (centeredOrbit q)) - (t + s • Φ (centeredOrbit p))‖ =
      s * ‖normalized q - normalized p‖ := by
  calc
    ‖(t + s • Φ (centeredOrbit q)) - (t + s • Φ (centeredOrbit p))‖ =
        ‖s • (Φ (centeredOrbit q) - Φ (centeredOrbit p))‖ := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    _ = s * ‖Φ (centeredOrbit q) - Φ (centeredOrbit p)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    _ = s * ‖centeredOrbit q - centeredOrbit p‖ := by rw [← map_sub, Φ.norm_map]
    _ = s * ‖normalized q - normalized p‖ := by rw [centeredOrbit_dist]

theorem similarity_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (hn : 0 < n) (t : E) (s : ℝ) (hs : 0 < s) (Φ : plane n →ₗᵢ[ℝ] E) :
    Function.Injective (fun p => t + s • Φ (centeredOrbit p)) := by
  intro p q hpq
  change t + s • Φ (centeredOrbit p) = t + s • Φ (centeredOrbit q) at hpq
  by_contra hne
  have hnorm := norm_pos_of_injective (normalized_injective n hn) hne
  have hd := similarity_dist t s hs Φ p q
  rw [hpq, sub_self, norm_zero] at hd
  have hz := (mul_eq_zero.mp hd.symm).resolve_left hs.ne'
  exact (norm_pos_iff.mp hnorm) (norm_eq_zero.mp hz)

theorem optimal_distortion_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (hn : 0 < n) (f : P n → E) (hf : Function.Injective f) :
    distortion f = target n ↔
      ∃ (t : E) (s : ℝ) (Φ : plane n →ₗᵢ[ℝ] E), 0 < s ∧
        ∀ p, f p = t + s • Φ (centeredOrbit p) := by
  constructor
  · intro h
    let A := expansion f
    let B := contraction f
    have hA : 0 < A := expansion_pos_of_injective hn hf
    have hB : 0 < B := contraction_pos_of_injective hn hf
    have hprod : A * B = target n := h
    have hd : (A * B) ^ 2 = targetSq n := by
      calc
        (A * B) ^ 2 = (target n) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hprod
        _ = targetSq n := Real.sq_sqrt (targetSq_nonneg n)
    have hd' : (A * B) ^ 2 = 3 * ((n : ℝ) + 1) * n / (2 * ((n : ℝ) + 2)) := by
      simpa only [targetSq] using hd
    have hedgeA : ∀ p : P n, ∀ j : Fin n, ‖f (p * adjSwap j) - f p‖ ≤ A :=
      fun p j => norm_adjSwap_le_expansion f p j
    have hlowerB : ∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ B * ‖f q - f p‖ :=
      fun p q => dist_le_contraction_mul hf p q
    obtain ⟨t, Φ, hΦ⟩ := optimal_unnormalized_similarity n hn f A B hA hedgeA hd' hlowerB
    exact ⟨t, A, Φ, hA, hΦ⟩
  · rintro ⟨t, s, Φ, hs, hfEq⟩
    rw [funext hfEq]
    have hfinj := similarity_injective n hn t s hs Φ
    apply le_antisymm
    · have hexp : expansion (fun p => t + s • Φ (centeredOrbit p)) ≤ s := by
        apply expansion_le
        rintro ⟨p, q⟩
        by_cases hpq : p = q
        · subst q
          simp only [expansionRatio]
          exact hs.le
        have hr : ‖normalized q - normalized p‖ / ((swapGraph n).dist p q : ℝ) ≤ 1 := by
          have hh := expansionRatio_le_expansion (normalized (n := n)) (p, q)
          simpa only [expansionRatio, ite_eq_right hpq, normalized_expansion n hn] using hh
        simp only [expansionRatio, ite_eq_right hpq]
        rw [similarity_dist t s hs Φ p q, mul_div_assoc]
        calc
          s * (‖normalized q - normalized p‖ / ((swapGraph n).dist p q : ℝ)) ≤ s * 1 :=
            mul_le_mul_of_nonneg_left hr hs.le
          _ = s := mul_one s
      have hcon : contraction (fun p => t + s • Φ (centeredOrbit p)) ≤ target n / s := by
        apply contraction_le
        rintro ⟨p, q⟩
        by_cases hpq : p = q
        · subst q
          simp only [contractionRatio]
          exact div_nonneg (Real.sqrt_nonneg _) hs.le
        have hr : ((swapGraph n).dist p q : ℝ) / ‖normalized q - normalized p‖ ≤ target n := by
          have hh := contractionRatio_le_contraction (normalized (n := n)) (p, q)
          simpa only [contractionRatio, ite_eq_right hpq, normalized_contraction n hn] using hh
        simp only [contractionRatio, ite_eq_right hpq]
        rw [similarity_dist t s hs Φ p q, mul_comm s ‖normalized q - normalized p‖,
          div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right hr hs.le
      change expansion (fun p => t + s • Φ (centeredOrbit p)) *
        contraction (fun p => t + s • Φ (centeredOrbit p)) ≤ target n
      calc
        expansion (fun p => t + s • Φ (centeredOrbit p)) *
            contraction (fun p => t + s • Φ (centeredOrbit p)) ≤ s * (target n / s) :=
          mul_le_mul hexp hcon (contraction_nonneg _) hs.le
        _ = target n := by field_simp
    · exact target_le_distortion n hn _ hfinj

noncomputable def rankedTarget (N : ℕ) : ℝ :=
  Real.sqrt (3 * (N : ℝ) * ((N : ℝ) - 1) / (2 * ((N : ℝ) + 1)))

theorem rankedTarget_eq_target (N n : ℕ) (hN : 2 ≤ N) (hn : N = n + 1) :
    rankedTarget N = target n := by
  subst N
  unfold rankedTarget target targetSq
  congr 1
  push_cast
  ring

theorem wave36_5_ranked_closure (N n : ℕ) (hN : 2 ≤ N) (hn : N = n + 1) :
    Function.Injective (normalized (n := n)) ∧
      distortion (normalized (n := n)) = rankedTarget N ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (f : P n → E), Function.Injective f → rankedTarget N ≤ distortion f) ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (f : P n → E), Function.Injective f →
          (distortion f = rankedTarget N ↔
            ∃ (t : E) (s : ℝ) (Φ : plane n →ₗᵢ[ℝ] E), 0 < s ∧
              ∀ p, f p = t + s • Φ (centeredOrbit p))) := by
  have hnpos : 0 < n := by omega
  have htarget := rankedTarget_eq_target N n hN hn
  rw [htarget]
  exact ⟨normalized_injective n hnpos, normalized_distortion n hnpos,
    fun _ hf => target_le_distortion n hnpos _ hf,
    fun _ hf => optimal_distortion_iff n hnpos _ hf⟩

#print axioms rankedTarget_eq_target
#print axioms normalized_distortion
#print axioms target_le_distortion
#print axioms optimal_distortion_iff
#print axioms wave36_5_ranked_closure

end KiwiLean.Wave36_5Closure
