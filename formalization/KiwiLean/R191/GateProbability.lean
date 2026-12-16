import KiwiLean.R191.GatePack
import KiwiLean.R191.GainAsymptotics

/-!
# R191: iid probability of the gate configuration

Different assignments of the designated point labels are disjoint. For
each assignment we use an actual rectangle in the iid product, giving
a uniform lower bound independent of the body and the cap.
-/

set_option autoImplicit false
open MeasureTheory Finset Filter

noncomputable section

namespace KiwiLean.R191.GatePack

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {C : Set E} {d m : ℕ} {u : ℝ}
  (P : GatePack μ C d u)

/-- The rectangular factor prescribed at each old sample index. -/
private def cell (σ : Option (Fin d) ↪ Fin m) (j : Fin m) : Set E := by
  classical
  exact if h : j ∈ Set.range σ then P.gate h.choose else Cᶜ

private theorem cell_gate (σ : Option (Fin d) ↪ Fin m) (i : Option (Fin d)) :
    P.cell σ (σ i) = P.gate i := by
  have h : σ i ∈ Set.range σ := ⟨i,rfl⟩
  rw [cell,dite_eq_left h, σ.injective h.choose_spec]

private theorem cell_out (σ : Option (Fin d) ↪ Fin m) {j : Fin m} (h : j ∉ Set.range σ) :
    P.cell σ j = Cᶜ := by rw [cell,dite_eq_right h]

private theorem assignment_eq_pi (σ : Option (Fin d) ↪ Fin m) :
    P.assignment σ = Set.univ.pi (P.cell σ) := by
  ext y
  rw [Set.mem_univ_pi]
  constructor
  · rintro ⟨hg,ho⟩ j
    by_cases hj : j ∈ Set.range σ
    · obtain ⟨i,rfl⟩ := hj
      rw [P.cell_gate]
      exact hg i
    · rw [P.cell_out σ hj]
      exact ho j hj
  · intro h
    exact ⟨fun i => (P.cell_gate σ i) ▸ h (σ i), fun j hj => by
      have hh := h j
      rw [P.cell_out σ hj] at hh
      exact hh⟩

theorem assignment_measurable (σ : Option (Fin d) ↪ Fin m) : MeasurableSet (P.assignment σ) := by
  rw [P.assignment_eq_pi]
  refine MeasurableSet.pi (Set.to_countable _) (fun j _ => ?_)
  unfold cell
  split
  · exact P.measurable_gate _
  · exact P.measurable_cap.compl

theorem occupied_measurable : MeasurableSet {y : Fin m → E | P.occupied y} := by
  simp only [occupied,Set.ofPred_exists]
  exact MeasurableSet.iUnion (P.assignment_measurable)

private theorem assignment_disjoint :
    Pairwise (fun i j : Option (Fin d) ↪ Fin m =>
      Disjoint (P.assignment i) (P.assignment j)) := by
  intro σ τ hστ
  rw [Set.disjoint_left]
  rintro y ⟨hσ,_⟩ ⟨hτ,hout⟩
  apply hστ
  ext i : 1
  have h : σ i ∈ Set.range τ := by
    by_contra hn
    exact hout _ hn (P.gate_sub i (hσ i))
  obtain ⟨j,hj⟩ := h
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (P.gate_disjoint hne) (hσ i) (hj ▸ hτ j)
  exact hj.symm.trans (congrArg τ hij.symm)

variable [IsProbabilityMeasure μ]

private theorem assignment_lower (hu : 0 ≤ u) (σ : Option (Fin d) ↪ Fin m) :
    u^(d+1) * (1-μ.real C)^(m-(d+1)) ≤ (iid μ m).real (P.assignment σ) := by
  classical
  let S := (univ : Finset (Option (Fin d))).map σ
  have hs : S.card = d+1 := by simp [S]
  have hi (j : Fin m) : j ∈ S ↔ j ∈ Set.range σ := by simp [S, Set.mem_range]
  have hp : (∏ j : Fin m, if j ∈ S then u else 1-μ.real C) =
      u^(d+1) * (1-μ.real C)^(m-(d+1)) := by
    rw [prod_ite]
    have h₁ : univ.filter (fun j => j ∈ S) = S := by ext; simp
    have h₂ : univ.filter (fun j => j ∉ S) = univ \ S := by ext; simp
    rw [h₁,h₂,prod_const,prod_const,card_sdiff_of_subset (subset_univ _),hs,
      card_univ,Fintype.card_fin]
  rw [← hp,Measure.real_def (iid μ m),P.assignment_eq_pi,iid,Measure.pi_pi,ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · split
    · exact hu
    · exact sub_nonneg.mpr measureReal_le_one
  · split
    next hj =>
      obtain ⟨i,rfl⟩ := (hi j).mp hj
      rw [P.cell_gate]
      exact P.gate_mass _
    next hj =>
      rw [P.cell_out σ (mt (hi j).mpr hj)]
      exact (probReal_compl_eq_one_sub P.measurable_cap).ge

/-- All assignments are disjoint. The smaller binomial count already suffices. -/
theorem occupied_lower (hu : 0 ≤ u) :
    (m.choose (d+1):ℝ) * u^(d+1) * (1-μ.real C)^(m-(d+1)) ≤
      (iid μ m).real {y | P.occupied y} := by
  have he : {y : Fin m → E | P.occupied y} = ⋃ σ, P.assignment σ := by ext; simp [occupied]
  rw [he,measureReal_iUnion_fintype P.assignment_disjoint P.assignment_measurable]
  refine le_trans ?_ (sum_le_sum (s := univ) (fun σ _ => P.assignment_lower hu σ))
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_option,Fintype.card_fin,
    Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  have : 0 ≤ 1 - μ.real C := sub_nonneg.mpr measureReal_le_one
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.choose_le_descFactorial m (d+1)) (by positivity)) (by positivity)


/-- Scalar threshold independent of the ambient space and all geometry.
The old sample has m points, the final sample m+1. -/
theorem gate_probability_scale (d : ℕ) {β : ℝ} (hb : 0 < β) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, c ≤ 2/((m:ℝ)+1) →
      p ≤ (m.choose (d+1):ℝ) * (β/((m:ℝ)+1))^(d+1) * (1-c)^(m-(d+1)) := by
  obtain ⟨p,hp,h⟩ := wet_asymptotic (d+1) (show (0:ℝ) < 1 by norm_num)
    (show 0 < β/2 by positivity) (show (0:ℝ) < 2 by norm_num)
  refine ⟨p,hp,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with m hm hm'
  intro c hc
  have hm₀ : 2 ≤ (m:ℝ) := by exact_mod_cast hm'
  have hm₁ : 0 < (m:ℝ) := by linarith
  have hβ : β/2/m ≤ β/((m:ℝ)+1) := by
    rw [show β/2/m = β/(2*m) by ring]
    exact div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)
  have hc' : c ≤ 2/(m:ℝ) :=
    hc.trans (div_le_div_of_nonneg_left (by norm_num) hm₁ (by linarith))
  have hs : 0 ≤ 1 - 2/(m:ℝ) := sub_nonneg.mpr ((div_le_one hm₁).mpr hm₀)
  rw [one_mul] at hm
  exact hm.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβ _) (by positivity))
    (pow_le_pow_left₀ hs (sub_le_sub_left hc' _) _) (by positivity) (by positivity))

end KiwiLean.R191.GatePack
