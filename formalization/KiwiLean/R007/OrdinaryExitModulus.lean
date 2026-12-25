import KiwiLean.R007.OrdinaryExitCurve
import KiwiLean.R007.OrdinaryPinnedMeshPrice

/-! Uniform modulus of continuity for the original untruncated
thermal observations on the retained wall scale. The statement
controls every pair of integer cuts, without a mesh union bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.Switch.Low KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory ProbabilityTheory Topology

def exitOscillation (m : ℕ) (a ρ δ : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ k l : ℕ, a * ((m : ℝ)+1) ≤ k ∧ k ≤ l ∧ l ≤ m+1 ∧
    ((l-k : ℕ) : ℝ) / ((m : ℝ)+1) ≤ ρ ∧ δ < |f l - f k|

theorem ordinary_exit_modulus_choice (a C : ℝ) {δ η : ℝ} (hp : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ C * sqrt (((2/a)^2 * normalMoment 2) / (δ^2/ρ)) ≤ η := by
  let B := (2/a)^2 * normalMoment 2
  have decay : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have cost : Tendsto (fun n : ℕ => C * sqrt (B * (1/((n : ℝ)+1)) / δ^2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,zero_div] using (((decay.const_mul B).div_const (δ^2)).sqrt.const_mul C)
  obtain ⟨n,h⟩ := (cost.eventually (gt_mem_nhds hp)).exists
  refine ⟨1/((n : ℝ)+1),by positivity,?_⟩
  rw [div_div_eq_mul_div]
  exact h.le

theorem ordinary_full_exit_modulus {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a δ η : ℝ} (ap : 0 < a) (au : a ≤ 1) (dp : 0 < δ) (hp : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {m : ℕ}, 0 < m → ∀ {M : ℝ}, 0 < M → (m : ℝ) ≤ M →
    ∀ (r : Bool) {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      (P.restrict A).real {z | exitOscillation m a ρ δ (fun k => ordinaryFullExitRead J r m M k z)} ≤
        P.real A * η := by
  obtain ⟨R,ra,_,_⟩ := ordinary_exit_width_budget (δ := δ) 1 ap hp
  obtain ⟨C,c0,S⟩ := physical_exit_mesh_price law R
  obtain ⟨ρ,rp,price⟩ := ordinary_exit_modulus_choice (δ := δ) a C hp
  refine ⟨ρ,rp,?_⟩
  intro m hm M mp lim r ι _ t h T time times levels A
  let N := m+1
  let L := ⌈a * (N : ℝ)⌉₊
  let d := N-L
  let w := fun i => ordinaryExitCoeff r m M (L+i)
  let u := fun i : Fin d => logCell (L+i.val)
  let X := fun z => thresholdCurve L w (fun i => J (u i) z)
  have np : 0 < N := Nat.succ_pos _
  have n0 : 0 < (N : ℝ) := by exact_mod_cast np
  have lp : 0 < L := Nat.ceil_pos.mpr (mul_pos ap n0)
  have lo : a * (N : ℝ) ≤ L := Nat.le_ceil _
  have hi : L ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left n0.le au)
  have near := (mul_le_mul_of_nonneg_right ra n0.le).trans lo
  have wb : ∀ i ∈ Finset.range d, |w i| ≤ 2 := by
    intro i hi'
    have lt : i < N-L := Finset.mem_range.mp hi'
    exact ordinary_exit_coeff_bound hm mp lim r (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  have supp (i : Fin d) : sheetSupported (capSupport T R) (u i) := by
    have H := unscaled_log_cell_cap lp hi near i
    simpa only [N,Nat.cast_succ,T,u] using H
  have Q := S np L N lp w (by norm_num : (0 : ℝ) ≤ 2) wb u
    (unscaled_log_cell_law law L d) t h time times levels supp rp dp
  let bad := {z | ∃ k l : ℕ, k ≤ l ∧ l ≤ N ∧ ((l-k : ℕ) : ℝ)/N ≤ ρ ∧
    δ < |(X z l-X z k)/sqrt (N : ℝ)|}
  have sub : {z | exitOscillation m a ρ δ (fun k => ordinaryFullExitRead J r m M k z)} ⊆ bad := by
    rintro z ⟨k,l,late,kl,up,span,miss⟩
    refine ⟨k,l,kl,up,by simpa only [N,Nat.cast_succ] using span,?_⟩
    rw [ordinary_full_exit_increment J r m M ap au kl late] at miss
    exact miss
  apply (measureReal_mono sub (measure_ne_top (P.restrict A) _)).trans
  apply Q.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply le_trans _ price
  apply mul_le_mul_of_nonneg_left _ c0
  exact sqrt_le_sqrt (div_le_div_of_nonneg_right (ordinary_exit_energy_bound np ap lo) (by positivity))

#print axioms ordinary_full_exit_modulus
end KiwiLean.R007.Gaussian
