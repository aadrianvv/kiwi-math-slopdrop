import KiwiLean.R007.OrdinaryExitMeshTransfer

/-! Simultaneous finite-mesh comparison of the two channels. Only the
original sheet is restricted by the wall. The two fixed cap readings
use the same translated observation interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal Topology ProbabilityTheory MeasureTheory

def ordinaryExitPairRead {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (m : ℕ) (M ε : ℝ) (k : ℕ) (z : Ω × Ω) : ℝ :=
  ordinaryExitRead J false m M ε k z.1 + ordinaryExitRead J true m M ε k z.2

def shiftedExitPairRead {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (R ε θ x : ℝ) (m : ℕ) (z : Ω × Ω) : ℝ :=
  shiftedExitRead J false R ε θ x m z.1 + shiftedExitRead J true R ε θ x m z.2

theorem retained_exit_pair_transfer {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {I : Type} [Fintype I] {m : ℕ → ℕ} {k : I → ℕ → ℕ}
    {M : ℕ → ℝ} {x : I → ℝ} {ε θ : ℝ}
    (ml : Tendsto m atTop atTop) (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (tp : 0 < θ)
    (cut : ∀ i, Tendsto (fun n => (k i n : ℝ) / ((m n : ℝ)+1)) atTop (𝓝 (x i)))
    {R : ℕ} (width : exp (-(R : ℝ)) ≤ ε)
    {δ η : ℝ} (dp : 0 < δ) (hp : 0 < η) :
    ∀ᶠ n in atTop, ∀ {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      ((P.restrict A).prod P).real {z | ∃ i, δ ≤ |ordinaryExitPairRead J (m n) (M n) ε (k i n) z -
        shiftedExitPairRead J R ε θ (x i) (m n) z|} ≤ P.real A * η := by
  have H (r : Bool) := retained_exit_mesh_transfer law ml cap heat tp cut r width
    (half_pos dp) (half_pos hp)
  filter_upwards [H false,H true] with n own res
  intro ι _ t h T time times levels A
  let Q := (P.restrict A).prod P
  let E := fun r => {z | ∃ i, δ/2 ≤ |ordinaryExitRead J r (m n) (M n) ε (k i n) z -
      shiftedExitRead J r R ε θ (x i) (m n) z|}
  have a : (P.restrict A).real (E false) ≤ P.real A * (η/2) := own t h time times levels
  have b : P.real (E true) ≤ η/2 := by
    have B := res (fun _ : Empty => 0) (fun _ => 0) time (fun i => i.elim) (fun i => i.elim)
    simpa only [IsEmpty.forall_iff,Set.ofPred_true,Measure.restrict_univ,probReal_univ,one_mul,E] using B
  have sub : {z | ∃ i, δ ≤ |ordinaryExitPairRead J (m n) (M n) ε (k i n) z -
        shiftedExitPairRead J R ε θ (x i) (m n) z|} ⊆
        (E false ×ˢ univ) ∪ (univ ×ˢ E true) := by
    rintro ⟨z,w⟩ ⟨i,hi⟩
    by_cases hz : z ∈ E false
    · exact Or.inl ⟨hz,mem_univ _⟩
    apply Or.inr
    refine ⟨mem_univ _,i,?_⟩
    have u : |ordinaryExitRead J false (m n) (M n) ε (k i n) z -
        shiftedExitRead J false R ε θ (x i) (m n) z| < δ/2 :=
      lt_of_not_ge (fun p => hz ⟨i,p⟩)
    simp only [ordinaryExitPairRead,shiftedExitPairRead,add_sub_add_comm] at hi
    have v := hi.trans (abs_add_le _ _)
    linarith only [u,v]
  apply (measureReal_mono sub (measure_ne_top Q _)).trans
  apply (measureReal_union_le ..).trans
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one,measureReal_restrict_apply_univ]
  exact (add_le_add a (mul_le_mul_of_nonneg_left b measureReal_nonneg)).trans_eq (by ring)

#print axioms retained_exit_pair_transfer
end KiwiLean.R007.Gaussian
