import KiwiLean.R007.ExactQuarterSplitGeometry
/-! An actual finite grid of the late interval as the two integer
Durfee sides approach their common saddle. Both directions of the
grid comparison fit in O(gamma M) integer steps and a fixed horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
def quarterMeshRadius (M γ:ℝ)(G:ℕ):ℝ:=(SideCLT.b-1/4)/G+γ+1/M
theorem quarter_split_mesh {M γ:ℝ}(big:32≤M)(gg:1/M≤γ)(G:ℕ)(gp:0<G)
    (fine:(SideCLT.b-1/4)/(G:ℝ)≤γ)(H:ℕ)(hl:M/2≤(H:ℝ))(hr:(H:ℝ)≤M)(close:|(H:ℝ)/M-SideCLT.b|≤γ):
    ∃J m:ℕ,(J:ℝ)≤2*M ∧ (m:ℝ)≤5*γ*M ∧ quarterMeshRadius M γ G≤3*γ ∧
    CutMesh M (quarterMeshRadius M γ G) (quarterSide M) H J m (uniformKnot (1/4) SideCLT.b G):=by
  let L:=quarterSide M;let J:=max H (⌊M*SideCLT.b⌋₊+1);let m:=⌈4*γ*M⌉₊
  have mp:0<M:=by linarith
  have one:1≤γ*M:=(div_le_iff₀ mp).mp gg
  have gn:0≤γ:=(one_div_nonneg.mpr mp.le).trans gg
  have bl:1/4<SideCLT.b:=by unfold SideCLT.b;linarith only[log_two_gt_d9]
  have br:SideCLT.b≤1:=by unfold SideCLT.b;linarith only[log_two_lt_d9]
  have l0:(L:ℝ)≤M/4:=Nat.floor_le (div_nonneg mp.le (by norm_num))
  have l1:M/4<(L:ℝ)+1:=Nat.lt_floor_add_one _
  have lt0:((L+1:ℕ):ℝ)≤H:=by push_cast;linarith only[l0,hl,big]
  have leJ:(J:ℝ)≤2*M:=by
    have Hs:(⌊M*SideCLT.b⌋₊:ℝ)≤M:=(Nat.floor_le (mul_nonneg mp.le (by linarith only[bl]))).trans (mul_le_of_le_one_right mp.le br)
    dsimp only[J];rw[Nat.cast_max,Nat.cast_add_one,max_le_iff];constructor <;> linarith
  have up:(m:ℝ)<4*γ*M+1:=Nat.ceil_lt_add_one (by positivity)
  have dn:4*γ*M≤(m:ℝ):=Nat.le_ceil _
  have r:quarterMeshRadius M γ G≤3*γ:=by unfold quarterMeshRadius;linarith only[fine,gg]
  have left:|((L+1:ℕ):ℝ)/M-1/4|≤γ:=by
    rw[abs_le];constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ mp];push_cast;nlinarith only[l1,mul_nonneg gn mp.le]
    · rw [sub_le_iff_le_add,div_le_iff₀ mp];push_cast;nlinarith only[l0,one]
  refine ⟨J,m,leJ,by linarith only[up,one],r,?_⟩
  apply finite_net_covers_moving mp (by norm_num:0≤(1/4:ℝ)) bl.le (div_nonneg (sub_nonneg.mpr bl.le) (Nat.cast_nonneg G))
     (by exact_mod_cast lt0) (le_max_left ..) (le_max_right ..) left close _ (uniform_grid_mem bl.le gp) (fun _ q=>actual_uniform_net bl gp q)
  have B:=mul_le_mul_of_nonneg_left r mp.le
  change M*quarterMeshRadius M γ G+1≤(m:ℝ)
  nlinarith only[B,dn,one]
#print axioms quarter_split_mesh
end KiwiLean.R007.BlockFourier.MacroBridge
