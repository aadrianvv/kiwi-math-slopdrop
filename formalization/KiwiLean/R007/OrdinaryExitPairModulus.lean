import KiwiLean.R007.OrdinaryExitModulus

/-! The two untruncated channels move little simultaneously on nearby
late cuts. The bound is uniform in the retained wall and temperature. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem ordinary_full_exit_pair_modulus {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a δ η : ℝ} (ap : 0 < a) (au : a ≤ 1) (dp : 0 < δ) (hp : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {m : ℕ}, 0 < m → ∀ {M : ℝ}, 0 < M → (m : ℝ) ≤ M →
    ∀ {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      ((P.restrict A).prod P).real {z | exitOscillation m a ρ δ (fun k => ordinaryFullExitPair J m M k z)} ≤
        P.real A * η := by
  obtain ⟨ρ,rp,S⟩ := ordinary_full_exit_modulus law ap au (half_pos dp) (half_pos hp)
  refine ⟨ρ,rp,?_⟩
  intro m hm M mp lim ι _ t h T time times levels A
  let Q := (P.restrict A).prod P
  let E := fun r => {z | exitOscillation m a ρ (δ/2) (fun k => ordinaryFullExitRead J r m M k z)}
  have first : (P.restrict A).real (E false) ≤ P.real A * (η/2) :=
    S hm mp lim false t h time times levels
  have second : P.real (E true) ≤ η/2 := by
    have H := S hm mp lim true (fun _ : Empty => 0) (fun _ => 0) time (fun i => i.elim) (fun i => i.elim)
    simpa only [IsEmpty.forall_iff,Set.ofPred_true,Measure.restrict_univ,probReal_univ,one_mul,E] using H
  have sub : {z | exitOscillation m a ρ δ (fun k => ordinaryFullExitPair J m M k z)} ⊆
      (E false ×ˢ univ) ∪ (univ ×ˢ E true) := by
    rintro ⟨z,w⟩ ⟨k,l,late,kl,up,span,miss⟩
    by_cases hz : z ∈ E false
    · exact Or.inl ⟨hz,mem_univ _⟩
    have own : |ordinaryFullExitRead J false m M l z - ordinaryFullExitRead J false m M k z| ≤ δ/2 :=
      le_of_not_gt (fun b => hz ⟨k,l,late,kl,up,span,b⟩)
    refine Or.inr ⟨mem_univ _,k,l,late,kl,up,span,?_⟩
    simp only [ordinaryFullExitPair,add_sub_add_comm] at miss
    have v := miss.trans_le (abs_add_le _ _)
    linarith only [own,v]
  apply (measureReal_mono sub (measure_ne_top Q _)).trans
  apply (measureReal_union_le ..).trans
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one,measureReal_restrict_apply_univ]
  exact (add_le_add first (mul_le_mul_of_nonneg_left second measureReal_nonneg)).trans_eq (by ring)

#print axioms ordinary_full_exit_pair_modulus
end KiwiLean.R007.Gaussian
