import KiwiLean.R404.Dec23CentralRatioFromActualDisk
/-! Genuine finite-size bounds with no small additive floor on the left:
positive critical lower bound at every positive size and a simultaneous
relative bound, for every Bernoulli parameter in the central band. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Real Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_polynomial_floor_all_sizes {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ b H:ℝ,0<b ∧ 0≤H ∧ ∀ n:ℕ,0<n → b*(n:ℝ)^(-H)≤fullVolumeMass critical n := by
  obtain ⟨H,H0,floor⟩:=critical_polynomial_floor_from_disk hc lim
  obtain ⟨N,Nf⟩ := eventually_atTop.1 floor
  have initialFloor (K:ℕ):∃ b:ℝ,0<b ∧ b≤1 ∧ ∀ n:ℕ,0<n→ n≤K → b≤fullVolumeMass critical n := by
    induction K with
    | zero => exact ⟨1,zero_lt_one,le_rfl,fun _ hp h=>by omega⟩
    | succ K ih =>
      obtain ⟨b,bp,b1,bd⟩:=ih
      have cp:=positive_exact_mass critical (by norm_num [critical]) (by norm_num [critical]) (Nat.zero_lt_succ K)
      refine ⟨min b (fullVolumeMass critical (K+1)),lt_min bp cp,(min_le_left _ _).trans b1,?_⟩
      intro n hn h
      by_cases last:n=K+1
      · subst n; exact min_le_right _ _
      · exact (min_le_left _ _).trans (bd n hn (by omega))
  obtain ⟨b,bp,b1,bd⟩:=initialFloor N
  refine ⟨b,H,bp,H0,?_⟩
  intro n hn
  by_cases big:N≤n
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) (-H)) b1).trans (Nf n big)
  · have one:(n:ℝ)^(-H)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn : (1:ℝ)≤n) (neg_nonpos.mpr H0)
    exact (mul_le_of_le_one_right bp.le one).trans (bd n hn (by omega))

theorem central_relative_uniform_budget {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) (j:ℕ):
    ∃ C:ℝ, 0<C ∧ ∀ᶠ n:ℕ in atTop, ∀p:Icc (0:ℝ) 1,
      sizeObservationScale n*|2*(p:ℝ)-1|≤1 →
      |fullVolumeMass p n/fullVolumeMass critical n-1| ≤
        (Real.exp (C*(sizeObservationScale n*|2*(p:ℝ)-1|))-1)+
          2*(n:ℝ)^(-((j:ℝ)+1)) := by
  obtain ⟨H,H0,floor⟩:=critical_polynomial_floor_from_disk hc lim
  let C:=80*((H+(j:ℝ))+1)+20
  have Hj:0≤H+(j:ℝ):=add_nonneg H0 (Nat.cast_nonneg _)
  refine ⟨C,by dsimp only [C];linarith,?_⟩
  filter_upwards [floor,central_size_comparison _ Hj,eventually_gt_atTop (0:ℕ)] with n small bd pos
  intro p window
  have np:0<(n:ℝ):=Nat.cast_pos.mpr pos
  have cp:0<fullVolumeMass critical n:=(Real.rpow_pos_of_pos np _).trans_le small
  rw [div_sub_one cp.ne',abs_div,abs_of_pos cp,div_le_iff₀ cp]
  refine (bd p window).trans ?_
  have split:(n:ℝ)^(-(H+j+1))=(n:ℝ)^(-((j:ℝ)+1))*(n:ℝ)^(-H):=by
    rw [←Real.rpow_add np];congr 1;ring
  rw [split,add_mul _ _ (fullVolumeMass critical n)]
  have small':=mul_le_mul_of_nonneg_left small (mul_nonneg (by norm_num : (0:ℝ)≤2)
     (Real.rpow_nonneg (Nat.cast_nonneg n) (-((j:ℝ)+1))))
  dsimp only [C]
  linarith only [small',show 2*((n:ℝ)^(-((j:ℝ)+1))*(n:ℝ)^(-H))=(2*(n:ℝ)^(-((j:ℝ)+1)))*(n:ℝ)^(-H) by ring]

#print axioms critical_polynomial_floor_all_sizes
#print axioms central_relative_uniform_budget
end KiwiLean.R404.Triangular