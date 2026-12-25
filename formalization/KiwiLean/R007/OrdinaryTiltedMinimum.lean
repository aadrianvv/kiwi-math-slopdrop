import KiwiLean.R007.OrdinaryTiltedExit

/-! Compact approximation for the linearly moving barrier. The last
rank has a possibly discontinuous extra area constraint and is matched
exactly by the last mesh point. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem exit_displacement_motion {a ρ δ : ℝ} (au : a ≤ 1) {p : ℕ} (pp : 0 < p)
    (mesh : 1 / (p:ℝ) ≤ ρ) (m : ℕ) (M r d : ℝ)
    (slow : |exitSlope (((m:ℝ)+1)/M) r| / p ≤ δ)
    {k : ℕ} (hk : k ∈ ordinaryLateRanks a m) :
    ∃ i : Fin (p+1), ordinaryExitRank a i m ≤ k ∧
      ((k - ordinaryExitRank a i m : ℕ):ℝ) / ((m:ℝ)+1) ≤ ρ ∧
      |exitDisplacement m M r d k - exitDisplacement m M r d (ordinaryExitRank a i m)| ≤ δ := by
  by_cases last : k = m+1
  · have dn : 0 ≤ δ := (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans slow
    have rn : 0 ≤ ρ := (div_nonneg zero_le_one (Nat.cast_nonneg _)).trans mesh
    exact ⟨Fin.last p,by simp [exit_rank_last au pp,last,dn,rn]⟩
  obtain ⟨i,ik,dist⟩ := ordinary_exit_grid_predecessor pp hk
  refine ⟨i,ik,dist.trans mesh,?_⟩
  have high := (ordinary_late_rank_iff.mp hk).2
  have km : k ≤ m := by omega
  have notLast : ordinaryExitRank a i m ≠ m+1 := by omega
  let c := exitSlope (((m:ℝ)+1)/M) r
  simp only [exitDisplacement,ite_eq_right last,ite_eq_right notLast,min_eq_left km,
    min_eq_left (ik.trans km),← sub_div,← mul_sub]
  rw [← Nat.cast_sub ik,mul_div_assoc,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ ((k - ordinaryExitRank a i m : ℕ):ℝ) / ((m:ℝ)+1))]
  exact (mul_le_mul_of_nonneg_left dist (abs_nonneg c)).trans
    ((by ring : |c| * (1 / (p:ℝ)) = |c| / p).trans_le slow)

theorem tilted_exit_minimum_close {a ρ δ : ℝ} (au : a ≤ 1) (dp : 0 < δ)
    {p : ℕ} (pp : 0 < p) (mesh : 1 / (p:ℝ) ≤ ρ) (m : ℕ) (M r d θ : ℝ)
    (f : ℕ → ℝ) (g : Fin (p+1) → ℝ)
    (slow : |exitSlope (((m:ℝ)+1)/M) r| / p ≤ δ)
    (offset : ∀ i : Fin (p+1), |exitDisplacement m M r d (ordinaryExitRank a i m) -
      exitOffset a θ r d i| ≤ δ)
    (smooth : ¬ exitOscillation m a ρ δ f)
    (near : ∀ i, |f (ordinaryExitRank a i m) - g i| ≤ δ) :
    |lateMinimum au m f (exitDisplacement m M r d) -
      exitGridMinimum (fun i => g i + exitOffset a θ r d i)| ≤ 4 * δ := by
  let b := exitDisplacement m M r d
  let v := fun i => g i + exitOffset a θ r d i
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add',← sub_le_iff_le_add]
    apply (Finset.le_inf'_iff Finset.univ_nonempty (fun i => -v i)).mpr
    intro i _
    have mem := ordinary_exit_rank_mem au pp i m
    have lower := Finset.inf'_le (fun j => -f j - b j) mem
    change lateMinimum au m f b ≤ _ at lower
    dsimp only [v,b] at *
    linarith only [lower,(abs_le.mp (near i)).1,(abs_le.mp (offset i)).1,dp]
  · rw [sub_le_iff_le_add',← sub_le_iff_le_add]
    apply (Finset.le_inf'_iff (ordinary_late_nonempty au m) (fun k => -f k - b k)).mpr
    intro k hk
    obtain ⟨i,ik,dist,changeB⟩ := exit_displacement_motion au pp mesh m M r d slow hk
    have price : exitGridMinimum v ≤ -v i := Finset.inf'_le (fun j => -v j) (Finset.mem_univ i)
    have osc : |f k - f (ordinaryExitRank a i m)| ≤ δ := le_of_not_gt fun bad =>
      smooth ⟨_,k,(ordinary_late_rank_iff.mp (ordinary_exit_rank_mem au pp i m)).1,
        ik,(ordinary_late_rank_iff.mp hk).2,dist,bad⟩
    dsimp only [v,b] at *
    linarith only [price,(abs_le.mp osc).2,(abs_le.mp (near i)).2,
      (abs_le.mp changeB).2,(abs_le.mp (offset i)).2]

def tiltedMinimum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (a θ r d : ℝ) (p R m : ℕ) (z : Ω × Ω) : ℝ :=
  exitGridMinimum fun i : Fin (p+1) =>
    shiftedExitPairRead J R (exp (-(R:ℝ))) θ (ordinaryExitPoint a i) m z + exitOffset a θ r d i

theorem retained_tilted_minimum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a δ η θ : ℝ} (ap : 0 < a) (au : a < 1) (dp : 0 < δ) (hp : 0 < η) (tp : 0 < θ)
    (r d : ℝ) :
    ∃ p R : ℕ, 0 < p ∧ exp (-(R : ℝ)) ≤ a ∧
    ∀ {m : ℕ → ℕ} {M : ℕ → ℝ},
    Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) →
    ∀ᶠ n in atTop, ∀ {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      ((P.restrict A).prod P).real {z | 4 * δ <
        |lateMinimum au.le (m n) (fun k => ordinaryFullExitPair J (m n) (M n) k z)
          (exitDisplacement (m n) (M n) r d) - tiltedMinimum J a θ r d p R (m n) z|} ≤
        P.real A * η := by
  obtain ⟨ρ,rp,S⟩ := ordinary_full_exit_pair_modulus law ap au.le dp (half_pos hp)
  obtain ⟨R,ra,H⟩ := ordinary_full_exit_approximation law ap dp (half_pos hp)
  have short : Tendsto (fun p : ℕ => |exitSlope θ r| / p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨p,pp,ps,bill⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds rp)).and
      (short.eventually (gt_mem_nhds dp)))).exists
  refine ⟨p,R,pp,ra,?_⟩
  intro m M ml cap heat
  let k := fun (i : Fin (p+1)) n => ordinaryExitRank a i (m n)
  let x := fun i : Fin (p+1) => ordinaryExitPoint a i
  have K := H (k := k) (x := x) ml cap heat tp (fun i => ordinary_exit_rank_limit ap i ml)
  have fees := ((((exit_heat_limit ml cap heat).sqrt.const_mul r).div_const
    (sqrt 2)).abs.div_const p).eventually (gt_mem_nhds bill)
  have off : ∀ᶠ n in atTop, ∀ i : Fin (p+1),
      |exitDisplacement (m n) (M n) r d (k i n) - exitOffset a θ r d i| ≤ δ := by
    apply eventually_all.mpr
    intro i
    filter_upwards [Metric.tendsto_nhds.mp
      (exit_offset_converges ap au ml cap heat tp r d pp i) δ dp] with n near
    simpa only [Real.dist_eq,k] using near.le
  filter_upwards [K,cap,ml.eventually_gt_atTop 0,fees,off] with n approx lim hm small offset
  intro ι _ t h T time times levels A
  have mp : 0 < M n := lt_of_lt_of_le (by exact_mod_cast hm) lim
  let Q := (P.restrict A).prod P
  let f := fun z j => ordinaryFullExitPair J (m n) (M n) j z
  let g := fun z i => shiftedExitPairRead J R (exp (-(R : ℝ))) θ (x i) (m n) z
  let B := {z | exitOscillation (m n) a ρ δ (f z)}
  let D := {z | ∃ i, δ ≤ |f z (k i n) - g z i|}
  have bad : Q.real B ≤ P.real A * (η/2) := S hm mp lim t h time times levels
  have hit : Q.real D ≤ P.real A * (η/2) := approx
    (fun i => (ordinary_late_rank_iff.mp (ordinary_exit_rank_mem au.le pp i (m n))).1)
    t h time times levels
  refine (measureReal_mono ?_ (measure_ne_top Q _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add bad hit).trans_eq (by ring)))
  intro z miss
  by_cases hz : z ∈ B
  · exact Or.inl hz
  apply Or.inr
  by_contra outside
  have near : ∀ i, |f z (k i n) - g z i| ≤ δ :=
    fun i => (lt_of_not_ge (fun v => outside ⟨i,v⟩)).le
  exact (not_lt_of_ge (tilted_exit_minimum_close au.le dp pp ps.le (m n)
    (M n) r d θ (f z) (g z) small.le offset hz near)) miss

#print axioms retained_tilted_minimum
end KiwiLean.R007.Gaussian
