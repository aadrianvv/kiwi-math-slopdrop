import KiwiLean.R404.TriangularShortcutMeshPower
/-! The numerical lattice rounding behind the fixed physical six-arm bound.
No percolation path, arm prior, or conditioned cluster law enters this lemma. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter
open scoped Topology
theorem shortcut_grid_estimates (θ δ η:ℝ) (th:0<θ) (θsmall:θ≤1/96) (δp:0<δ) (sep:256*δ≤η) :
    ∀ᶠ R:ℝ in atTop,0<R ∧
      2*((2*shortcutGridCells R δ+1:ℕ):ℝ)≤R*(16*δ) ∧
      2*(R*(θ*η))≤(shortcutTestCells R η:ℝ) ∧
      (16*δ)/(θ*η) ≤ (16/θ)*(((2*shortcutGridCells R δ+1:ℕ):ℝ)/(shortcutTestCells R η:ℝ)) := by
    have ηp:0<η:=by linarith only [δp,sep]
    have kp:0<(16:ℝ)/θ:=div_pos (by norm_num) th
    filter_upwards [eventually_ge_atTop (1/δ),eventually_gt_atTop (0:ℝ)] with R Rδ rp
    have mesh:(1:ℝ)≤R*δ:=(div_le_iff₀ δp).mp Rδ
    let r:=2*shortcutGridCells R δ+1
    let t:=shortcutTestCells R η
    have rlow:2*R*δ≤(shortcutGridCells R δ:ℝ):=Nat.le_ceil _
    have rhigh:(shortcutGridCells R δ:ℝ)<2*R*δ+1:=Nat.ceil_lt_add_one (by positivity)
    have tlow:R*η/16 < (t:ℝ)+1:=Nat.lt_floor_add_one _
    have thigh:(t:ℝ)≤R*η/16:=Nat.floor_le (by positivity)
    have sepR:=mul_le_mul_of_nonneg_left sep rp.le
    have tpos:0<(t:ℝ):=by nlinarith only [tlow,sepR,mesh]
    have rpos:(R*δ)≤(r:ℝ):=by dsimp only [r];push_cast;linarith only [rlow,mesh]
    have tbound:(t:ℝ)≤R*η:=by linarith only [thigh,mul_nonneg rp.le ηp.le]
    have vsmall:=mul_le_mul_of_nonneg_right θsmall ηp.le
    have Ry:=mul_le_mul_of_nonneg_left vsmall rp.le
    refine ⟨rp,?_,?_,?_⟩
    · push_cast;linarith only [rhigh,mesh]
    · change 2*(R*(θ*η))≤(t:ℝ)
      linarith only [Ry,tlow,sepR,mesh]
    · change (16*δ)/(θ*η)≤(16/θ)*((r:ℝ)/(t:ℝ))
      have cmp:(R*δ)/(R*η)≤(r:ℝ)/(t:ℝ):=div_le_div₀ (by positivity) rpos tpos tbound
      have id:(R*δ)/(R*η)=δ/η:=by field_simp [rp.ne',ηp.ne']
      rw [id] at cmp
      calc
        _ = (16/θ)*(δ/η) := by field_simp [th.ne',ηp.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left cmp kp.le
#print axioms shortcut_grid_estimates
end KiwiLean.R404.Triangular.OrdinaryArms
