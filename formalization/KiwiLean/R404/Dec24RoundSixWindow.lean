import KiwiLean.R404.Dec24PublishedRoundLaw
import KiwiLean.R404.Dec24ShortcutWindowScales
/-! Ordinary physical six-arm bound at fixed radii, in exactly the order
of quantifiers available in Camia–Newman (2007), Lemma 6.1, proof (11),
and its near-critical extension in Camia–Joosten–Meester (2010), discussion
of Remark 4.1 (arXiv:0803.3785, p. 13). Only below a fixed positive
characteristic-length fraction. No scale-uniform microscopic convergence
rate, prescribed arm word, or integer-mesh premise is added. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Function
open scoped ENNReal Topology
theorem shortcut_six_of_round (p:ℝ→Set.Icc (0:ℝ) 1) {D C β:ℝ}
    (dp:0<D) (_cp:0≤C) (bp:0<β) (prior:PublishedRound p D C β) :
    ∃ B:ℝ,0≤B ∧ ∀ δ η:ℝ,0<δ→256*δ≤η→η≤1→∀ᶠ R:ℝ in atTop,∀ c:Site,
      (siteLaw (p R)).real {ω|AnnularShortcutSixArms ω c (2*shortcutGridCells R δ+1) (shortcutTestCells R η)}
        ≤ B*(((2*shortcutGridCells R δ+1:ℕ):ℝ)/(shortcutTestCells R η:ℝ))^(2+β) := by
  let θ:=min (1/96:ℝ) (D/8)
  have th:0<θ:=lt_min (by norm_num) (by positivity)
  let K:=16/θ
  have kp:0<K:=div_pos (by norm_num) th
  let P:=2+β
  have pp:0≤P:=by dsimp [P];linarith only [bp]
  refine ⟨max 1 C*K^P,by positivity,?_⟩
  intro δ η δp sep η1
  have ηp:0<η:=by linarith only [δp,sep]
  let u:=16*δ
  let v:=θ*η
  have up:0<u:=by positivity
  have vp:0<v:=mul_pos th ηp
  have smallD:2*v≤D:=by
    have H:=mul_le_mul_of_nonneg_left η1 th.le
    have M:θ≤D/8:=min_le_right _ _
    dsimp [v];linarith only [H,M,dp]
  have estimates:=shortcut_grid_estimates θ δ η th (min_le_left _ _) δp sep
  by_cases small:u<v
  · have rad:∀ᶠ R:ℝ in atTop,u+R⁻¹<v:=by
      have lim:Tendsto (fun R:ℝ=>u+R⁻¹) atTop (𝓝 u):=by
        simpa only [add_zero] using ((tendsto_const_nhds (x:=u)).add (tendsto_inv_atTop_zero : Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0)))
      exact lim.eventually_lt_const small
    filter_upwards [estimates,rad,prior u v up small smallD] with R est gap prob c
    let x:=((2*shortcutGridCells R δ+1:ℕ):ℝ)/(shortcutTestCells R η:ℝ)
    have xp:0≤x:=by dsimp [x];positivity
    calc
      _ ≤ _ := measureReal_mono (inside_mixed est.1 est.2.1 est.2.2.1 gap)
      _ ≤ _ := prob c
      _ ≤ max 1 C*(K*x)^P := mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow (div_nonneg up.le vp.le) est.2.2.2 pp) (by positivity) (le_trans zero_le_one (le_max_left _ _))
      _ = _ := by rw [Real.mul_rpow kp.le xp];ring
  · filter_upwards [estimates] with R est c
    let x:=((2*shortcutGridCells R δ+1:ℕ):ℝ)/(shortcutTestCells R η:ℝ)
    have xp:0≤x:=by dsimp [x];positivity
    have one:1≤u/v := (one_le_div vp).mpr (le_of_not_gt small)
    have bnd:1≤(K*x)^P:=Real.one_le_rpow (one.trans est.2.2.2) pp
    calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ max 1 C*(K*x)^P := one_le_mul_of_one_le_of_one_le (le_max_left _ _) bnd
      _ = _ := by rw [Real.mul_rpow kp.le xp];ring
#print axioms shortcut_six_of_round
end KiwiLean.R404.Triangular.OrdinaryArms
