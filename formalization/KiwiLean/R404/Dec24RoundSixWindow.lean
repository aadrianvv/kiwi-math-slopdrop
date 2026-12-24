import KiwiLean.R404.Dec24OrdinaryRoundArms
import KiwiLean.R404.TriangularShortcutSixWindow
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
def PublishedRound (p:ℝ→Set.Icc (0:ℝ) 1) (D C β:ℝ) : Prop :=
  ∀ u v:ℝ,0<u→u<v→2*v≤D→∀ᶠ R:ℝ in atTop, ∀ c:Site,
    (siteLaw (p R)).real (mixedRound R (scaledEquilateral R c) u v) ≤ C*(u/v)^(2+β)

theorem shortcut_six_of_round (p:ℝ→Set.Icc (0:ℝ) 1) {D C β:ℝ}
    (dp:0<D) (cp:0≤C) (bp:0<β) (prior:PublishedRound p D C β) :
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
  have large:∀ᶠ R:ℝ in atTop,1≤R*δ:=by
    filter_upwards [eventually_ge_atTop (1/δ)] with R h;exact (div_le_iff₀ δp).mp h
  have estimates:∀ᶠ R:ℝ in atTop,0<R ∧
      2*((2*shortcutGridCells R δ+1:ℕ):ℝ)≤R*u ∧
      2*(R*v)≤(shortcutTestCells R η:ℝ) ∧
      u/v ≤ K*(((2*shortcutGridCells R δ+1:ℕ):ℝ)/(shortcutTestCells R η:ℝ)) := by
    filter_upwards [large,eventually_gt_atTop (0:ℝ),shortcutUnit_scales_eventually δp sep η1]
        with R mesh rp sizes
    let r:=2*shortcutGridCells R δ+1
    let t:=shortcutTestCells R η
    have rlow:2*R*δ≤(shortcutGridCells R δ:ℝ):=Nat.le_ceil _
    have rhigh:(shortcutGridCells R δ:ℝ)<2*R*δ+1:=Nat.ceil_lt_add_one (by positivity)
    have tlow:R*η/16 < (t:ℝ)+1:=Nat.lt_floor_add_one _
    have thigh:(t:ℝ)≤R*η/16:=Nat.floor_le (by positivity)
    have tp:0<(t:ℝ):=by exact_mod_cast sizes.1.trans sizes.2.1
    have sepR:=mul_le_mul_of_nonneg_left sep rp.le
    have rpos:(R*δ)≤(r:ℝ):=by dsimp [r];push_cast;nlinarith only [rlow,mesh]
    have tbound:(t:ℝ)≤R*η:=by nlinarith only [thigh,mul_nonneg rp.le ηp.le]
    have θsmall:θ≤1/96:=min_le_left _ _
    have vsmall:=mul_le_mul_of_nonneg_right θsmall ηp.le
    have Ry:=mul_le_mul_of_nonneg_left vsmall rp.le
    refine ⟨rp,?_,?_,?_⟩
    · dsimp [u];push_cast;nlinarith only [rhigh,mesh]
    · change 2*(R*(θ*η))≤(t:ℝ)
      nlinarith only [Ry,tlow,sepR,mesh]
    · change (16*δ)/(θ*η)≤(16/θ)*((r:ℝ)/(t:ℝ))
      have cmp:(R*δ)/(R*η)≤(r:ℝ)/(t:ℝ):=div_le_div₀ (by positivity) rpos tp tbound
      have id:(R*δ)/(R*η)=δ/η:=by field_simp
      rw [id] at cmp
      calc
        _ = (16/θ)*(δ/η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left cmp kp.le
  by_cases small:u<v
  · have rad:∀ᶠ R:ℝ in atTop,u+R⁻¹<v:=by
      have lim:Tendsto (fun R:ℝ=>u+R⁻¹) atTop (𝓝 u):=by simpa using
        (tendsto_const_nhds (x:=u)).add tendsto_inv_atTop_zero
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
