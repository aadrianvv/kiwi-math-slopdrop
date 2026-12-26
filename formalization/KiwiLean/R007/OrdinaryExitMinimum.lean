import KiwiLean.R007.OrdinaryExitGrid
import KiwiLean.R007.OrdinaryExitPairModulus

/-! Compact approximation to the minimum over *all* late integer
ranks. Both the translated white observations and the grid in cap
coordinates are fixed before the approximating sequence is chosen. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem ordinary_late_nonempty {a : ℝ} (au : a ≤ 1) (m : ℕ) :
    (ordinaryLateRanks a m).Nonempty :=
  ⟨_,ordinary_exit_rank_mem au (by decide : 0 < 1) 0 m⟩

def lateMinimum {a : ℝ} (au : a ≤ 1) (m : ℕ) (f b : ℕ → ℝ) : ℝ :=
  (ordinaryLateRanks a m).inf' (ordinary_late_nonempty au m) (fun k => -f k - b k)

def exitGridMinimum {p : ℕ} (g : Fin (p+1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => -g i)

theorem ordinary_exit_minimum_close {a ρ δ : ℝ} (au : a ≤ 1) (dp : 0 < δ)
    {p : ℕ} (pp : 0 < p) (mesh : 1 / (p : ℝ) ≤ ρ) (m : ℕ) (f b : ℕ → ℝ)
    (g : Fin (p+1) → ℝ)
    (small : ∀ k ∈ ordinaryLateRanks a m, |b k| ≤ δ)
    (smooth : ¬ exitOscillation m a ρ δ f)
    (near : ∀ i, |f (ordinaryExitRank a i m) - g i| ≤ δ) :
    |lateMinimum au m f b - exitGridMinimum g| ≤ 3 * δ := by
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add',← sub_le_iff_le_add]
    apply (Finset.le_inf'_iff Finset.univ_nonempty (fun i => -g i)).mpr
    intro i _
    let k := ordinaryExitRank a i m
    have mem := ordinary_exit_rank_mem au pp i m
    have lower : lateMinimum au m f b ≤ -f k - b k :=
      Finset.inf'_le (fun j => -f j - b j) mem
    have upper : |f k - g i| ≤ δ := near i
    linarith only [lower,(abs_le.mp upper).1,(abs_le.mp (small k mem)).1,dp]
  · rw [sub_le_iff_le_add',← sub_le_iff_le_add]
    apply (Finset.le_inf'_iff (ordinary_late_nonempty au m) (fun k => -f k - b k)).mpr
    intro k hk
    obtain ⟨i,ik,dist⟩ := ordinary_exit_grid_predecessor pp hk
    have price : exitGridMinimum g ≤ -g i := Finset.inf'_le (fun j => -g j) (Finset.mem_univ i)
    have osc : |f k - f (ordinaryExitRank a i m)| ≤ δ := le_of_not_gt fun bad =>
      smooth ⟨_,k,(ordinary_late_rank_iff.mp (ordinary_exit_rank_mem au pp i m)).1,
        ik,(ordinary_late_rank_iff.mp hk).2,dist.trans mesh,bad⟩
    linarith only [price,(abs_le.mp osc).2,(abs_le.mp (near i)).2,(abs_le.mp (small k hk)).2]

def shiftedExitMinimum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (a θ : ℝ) (p R m : ℕ) (z : Ω × Ω) : ℝ :=
  exitGridMinimum fun i : Fin (p+1) =>
    shiftedExitPairRead J R (exp (-(R : ℝ))) θ (ordinaryExitPoint a i) m z

theorem retained_exit_minimum_approximation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a δ η : ℝ} (ap : 0 < a) (au : a ≤ 1) (dp : 0 < δ) (hp : 0 < η) :
    ∃ p R : ℕ, 0 < p ∧ exp (-(R : ℝ)) ≤ a ∧
    ∀ {m : ℕ → ℕ} {M : ℕ → ℝ} {θ : ℝ},
    Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) → 0 < θ →
    ∀ᶠ n in atTop, ∀ {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ b : ℕ → ℝ, (∀ k ∈ ordinaryLateRanks a (m n), |b k| ≤ δ) →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      ((P.restrict A).prod P).real {z | 3 * δ <
        |lateMinimum au (m n) (fun k => ordinaryFullExitPair J (m n) (M n) k z) b -
          shiftedExitMinimum J a θ p R (m n) z|} ≤ P.real A * η := by
  obtain ⟨ρ,rp,S⟩ := ordinary_full_exit_pair_modulus law ap au dp (half_pos hp)
  obtain ⟨R,ra,H⟩ := ordinary_full_exit_approximation law ap dp (half_pos hp)
  obtain ⟨p,pp,ps⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds rp))).exists
  refine ⟨p,R,pp,ra,?_⟩
  intro m M θ ml cap heat tp
  let k := fun (i : Fin (p+1)) n => ordinaryExitRank a i (m n)
  let x := fun i : Fin (p+1) => ordinaryExitPoint a i
  have K := H (k := k) (x := x) ml cap heat tp (fun i => ordinary_exit_rank_limit ap i ml)
  filter_upwards [K,cap,ml.eventually_gt_atTop 0] with n approx lim hm
  intro ι _ t h T time times levels b small A
  have mp : 0 < M n := lt_of_lt_of_le (by exact_mod_cast hm) lim
  let Q := (P.restrict A).prod P
  let f := fun z j => ordinaryFullExitPair J (m n) (M n) j z
  let g := fun z i => shiftedExitPairRead J R (exp (-(R : ℝ))) θ (x i) (m n) z
  let B := {z | exitOscillation (m n) a ρ δ (f z)}
  let D := {z | ∃ i, δ ≤ |f z (k i n) - g z i|}
  have bad : Q.real B ≤ P.real A * (η/2) := S hm mp lim t h time times levels
  have hit : Q.real D ≤ P.real A * (η/2) := approx
    (fun i => (ordinary_late_rank_iff.mp (ordinary_exit_rank_mem au pp i (m n))).1)
    t h time times levels
  have sub : {z | 3 * δ < |lateMinimum au (m n) (f z) b - exitGridMinimum (g z)|} ⊆ B ∪ D := by
    intro z miss
    by_cases hz : z ∈ B
    · exact Or.inl hz
    apply Or.inr
    by_contra outside
    have near : ∀ i, |f z (k i n) - g z i| ≤ δ :=
      fun i => (lt_of_not_ge (fun v => outside ⟨i,v⟩)).le
    exact (not_lt_of_ge (ordinary_exit_minimum_close au dp pp ps.le (m n) (f z) b (g z)
      small hz near)) miss
  apply (measureReal_mono sub (measure_ne_top Q _)).trans
  exact (measureReal_union_le ..).trans ((add_le_add bad hit).trans_eq (by ring))

#print axioms ordinary_exit_minimum_close
#print axioms retained_exit_minimum_approximation
end KiwiLean.R007.Gaussian
