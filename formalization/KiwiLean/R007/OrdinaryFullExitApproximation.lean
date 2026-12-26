import KiwiLean.R007.OrdinaryExitDeletion

/-! Compact right-cap approximation on the rare-event scale. One cutoff
works for every finite mesh in a fixed exit interval. The index after
which the comparison holds may depend on the mesh. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.Switch.Low
open scoped ENNReal Topology

def ordinaryFullExitRead {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (r : Bool) (m : ℕ) (M : ℝ) (k : ℕ) (z : Ω) : ℝ :=
  (∑ i ∈ Finset.Ico 1 (m+1), ordinaryExitWeight r m M k i * J (logCell i) z) /
    sqrt ((m : ℝ)+1)

def ordinaryFullExitPair {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (m : ℕ) (M : ℝ) (k : ℕ) (z : Ω × Ω) : ℝ :=
  ordinaryFullExitRead J false m M k z.1 + ordinaryFullExitRead J true m M k z.2

theorem ordinary_full_exit_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (r : Bool) (m : ℕ) (M : ℝ)
    {ε : ℝ} (ep : 0 < ε) (eu : ε ≤ 1) {k : ℕ} (late : ε * ((m : ℝ)+1) ≤ k) (z : Ω) :
    ordinaryFullExitRead J r m M k z =
      ordinaryExitPrefix J r m M ε z + ordinaryExitRead J r m M ε k z := by
  let n := exitAddress (m+1) ε
  obtain ⟨eq,nm,low⟩ := ordinary_exit_prefix_size m ep eu
  have kept : exitRetainedIndices (m+1) ε = Finset.Ico (n+1) (m+1) := by
    rw [exitRetainedIndices,Nat.cast_add,Nat.cast_one,← eq]
  let f := fun i => ordinaryExitWeight r m M k i * J (logCell i) z
  have initial : (∑ i ∈ Finset.Ico 1 (n+1), f i) =
      ∑ i ∈ Finset.Ico 1 (n+1), ordinaryExitCoeff r m M i * J (logCell i) z := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨p,q⟩ := Finset.mem_Ico.mp hi
    have ip : 0 < (i : ℝ) := by exact_mod_cast p
    have high : (i : ℝ) ≤ k :=
      (show (i : ℝ) ≤ n by exact_mod_cast Nat.lt_succ_iff.mp q).trans (low.le.trans late)
    simp only [f,ordinaryExitWeight,min_eq_left ((one_le_div ip).mpr high),one_mul]
  have split := Finset.sum_Ico_consecutive f (show 1 ≤ n+1 by omega) (Nat.succ_le_succ nm)
  rw [ordinaryFullExitRead,ordinaryExitPrefix,ordinaryExitRead,kept,← add_div,← split,initial]

theorem ordinary_exit_width_budget (C : ℝ) {a η δ : ℝ} (ap : 0 < a) (hp : 0 < η) :
    ∃ R : ℕ, exp (-(R : ℝ)) ≤ a ∧ exp (-(R : ℝ)) ≤ 1 ∧
      C * sqrt (exp (-(R : ℝ))) / (δ/4) ≤ η/4 := by
  have decay : Tendsto (fun n : ℕ => exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have cost : Tendsto (fun n : ℕ => C * sqrt (exp (-(n : ℝ))) / (δ/4)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,zero_div] using (decay.sqrt.const_mul C).div_const (δ/4)
  obtain ⟨R,x,y⟩ := ((decay.eventually (gt_mem_nhds ap)).and
    (cost.eventually (gt_mem_nhds (by positivity : 0 < η/4)))).exists
  exact ⟨R,x.le,exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)),y.le⟩

theorem ordinary_full_exit_approximation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a δ η : ℝ} (ap : 0 < a) (dp : 0 < δ) (hp : 0 < η) :
    ∃ R : ℕ, exp (-(R : ℝ)) ≤ a ∧
    ∀ {I : Type} [Fintype I] {m : ℕ → ℕ} {k : I → ℕ → ℕ}
      {M : ℕ → ℝ} {x : I → ℝ} {θ : ℝ},
    Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) → 0 < θ →
    (∀ i, Tendsto (fun n => (k i n : ℝ) / ((m n : ℝ)+1)) atTop (𝓝 (x i))) →
    ∀ᶠ n in atTop, (∀ i, a * ((m n : ℝ)+1) ≤ k i n) →
      ∀ {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      ((P.restrict A).prod P).real {z | ∃ i, δ ≤ |ordinaryFullExitPair J (m n) (M n) (k i n) z -
        shiftedExitPairRead J R (exp (-(R : ℝ))) θ (x i) (m n) z|} ≤ P.real A * η := by
  obtain ⟨C,_,S⟩ := retained_exit_prefix_tail law
  obtain ⟨R,ra,eu,budget⟩ := ordinary_exit_width_budget (δ := δ) C ap hp
  let ε := exp (-(R : ℝ))
  have ep : 0 < ε := exp_pos _
  refine ⟨R,ra,?_⟩
  intro I _ m k M x θ ml cap heat tp cut
  have E := retained_exit_pair_transfer law ml cap heat tp cut (R := R) (ε := ε)
    le_rfl (half_pos dp) (half_pos hp)
  filter_upwards [E,ml.eventually_gt_atTop 0,cap] with n pair hm lim
  intro late ι _ t h T time times levels A
  let Q := (P.restrict A).prod P
  have mp : 0 < M n := lt_of_lt_of_le (by exact_mod_cast hm) lim
  let B := fun r => {z | δ/4 ≤ |ordinaryExitPrefix J r (m n) (M n) ε z|}
  let D := {z | ∃ i, δ/2 ≤ |ordinaryExitPairRead J (m n) (M n) ε (k i n) z -
      shiftedExitPairRead J R ε θ (x i) (m n) z|}
  have a0 : (P.restrict A).real (B false) ≤ P.real A * (η/4) := by
    apply (S hm mp lim ep eu false t h time times levels (by positivity : 0 < δ/4)).trans
    rw [mul_assoc,div_eq_mul_inv,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [div_eq_mul_inv] using budget) measureReal_nonneg
  have a1 : P.real (B true) ≤ η/4 := by
    have H := S hm mp lim ep eu true (fun _ : Empty => 0) (fun _ => 0)
      time (fun i => i.elim) (fun i => i.elim) (by positivity : 0 < δ/4)
    simp only [IsEmpty.forall_iff,Set.ofPred_true,Measure.restrict_univ,probReal_univ,one_mul] at H
    exact H.trans budget
  have a2 : Q.real D ≤ P.real A * (η/2) := pair t h time times levels
  have sub : {z | ∃ i, δ ≤ |ordinaryFullExitPair J (m n) (M n) (k i n) z -
      shiftedExitPairRead J R ε θ (x i) (m n) z|} ⊆
      ((B false ×ˢ univ) ∪ (univ ×ˢ B true)) ∪ D := by
    rintro ⟨z,w⟩ ⟨i,hi⟩
    by_cases hz : z ∈ B false
    · exact Or.inl (Or.inl ⟨hz,mem_univ _⟩)
    by_cases hw : w ∈ B true
    · exact Or.inl (Or.inr ⟨mem_univ _,hw⟩)
    apply Or.inr
    refine ⟨i,?_⟩
    have hz' : |ordinaryExitPrefix J false (m n) (M n) ε z| < δ/4 := lt_of_not_ge hz
    have hw' : |ordinaryExitPrefix J true (m n) (M n) ε w| < δ/4 := lt_of_not_ge hw
    have l : ε * ((m n : ℝ)+1) ≤ k i n :=
      (mul_le_mul_of_nonneg_right ra (by positivity : 0 ≤ (m n : ℝ)+1)).trans (late i)
    rw [ordinaryFullExitPair,ordinary_full_exit_split J false _ _ ep eu l,
      ordinary_full_exit_split J true _ _ ep eu l,add_add_add_comm,add_sub_assoc] at hi
    have r := hi.trans (abs_add_le _ _)
    have p := abs_add_le (ordinaryExitPrefix J false (m n) (M n) ε z)
      (ordinaryExitPrefix J true (m n) (M n) ε w)
    simp only [ordinaryExitPairRead] at r p ⊢
    linarith only [hz',hw',r,p]
  apply (measureReal_mono sub (measure_ne_top Q _)).trans
  apply (measureReal_union_le ..).trans
  apply (add_le_add (measureReal_union_le ..) a2).trans
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one,measureReal_restrict_apply_univ]
  have b := mul_le_mul_of_nonneg_left a1 (measureReal_nonneg (μ := P) (s := A))
  linarith only [a0,b]

#print axioms ordinary_full_exit_split
#print axioms ordinary_full_exit_approximation
end KiwiLean.R007.Gaussian
