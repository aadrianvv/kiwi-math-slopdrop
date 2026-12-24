import KiwiLean.R007.TerminalLocalLimit
/-! At the actual q=exp(-1/M) partition tilt, every macroscopic
consecutive terminal block has the uniform Gaussian local profile
along every standardized lattice-target sequence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem boltzmann_terminal_local_limit (N k n:ℕ→ℕ) (M:ℕ→ℝ) (hM:∀j,0<M j)
    (hN:∀j,1≤N j) (hdiv:Tendsto N atTop atTop)
    {u v a B ξ:ℝ} (hu:0<u) (hv:0<v) (ha:0<a) (hB:0<B)
    (mlo:∀j,u*(N j:ℝ)≤M j) (mhi:∀j,M j≤v*(N j:ℝ))
    (start:∀j,a*M j≤((k j+1:ℕ):ℝ)) (finish:∀j,((k j+2*N j:ℕ):ℝ)≤B*M j) :
    let b (j:ℕ):= k j+1
    let p (j:ℕ) (i:Fin (2*N j)):=geomSuccess (boltzTilt (M j) (hM j)) (k j+i.val)
    let s (j:ℕ):=terminalSd (N j) (b j) (p j)
    Tendsto (fun j=>(chargeMean (b j) (p j)-(n j:ℝ))/s j) atTop (𝓝 ξ) →
    Tendsto (fun j=>s j*(chargeLaw (b j) (p j)).real {n j})
      atTop (𝓝 (Real.sqrt (2*Real.pi)*Real.exp (-ξ^2/2)/(2*Real.pi))) := by
  intro b p s shift
  have Kp j : 0<(N j:ℝ) := by exact_mod_cast (show 0<N j by have := hN j;omega)
  let W (j:ℕ) (i:Fin (2*N j)) : ℝ := ((b j:ℝ)+i.val)
  have wA j i : a*M j≤W j i := (start j).trans (by dsimp [W,b];push_cast;exact le_add_of_nonneg_right (Nat.cast_nonneg _))
  have wB j (i:Fin (2*N j)) : W j i≤B*M j := by
    refine le_trans ?_ (finish j)
    dsimp [W,b]; exact_mod_cast (show k j+1+i.val≤k j+2*N j by omega)
  have P j i : 1-(p j i:ℝ) = Real.exp (-(W j i/M j)) := by
    change 1-(1-Real.exp (-1/M j)^(k j+i.val+1))=Real.exp (-(W j i/M j))
    rw [sub_sub_cancel,←Real.exp_nat_mul];congr 1;dsimp [W,b];push_cast;ring
  apply terminal_local_limit N b n p hN hdiv (δ:=1-Real.exp (-a)) (ρ:=Real.exp (-B))
    (a:=a*u) (B:=B*v) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))) (Real.exp_pos _)
    (mul_pos ha hu) (mul_pos hB hv) _ _ _ _ shift
  · intro j i
    have H := Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ (hM j)).mpr (wA j i)))
    linarith only [P j i,H]
  · intro j i;rw [P];exact Real.exp_le_exp.mpr (neg_le_neg ((div_le_iff₀ (hM j)).mpr (wB j i)))
  · intro j i
    apply (le_div_iff₀ (Kp j)).mpr
    calc
      _ = a*(u*(N j:ℝ)) := by ring
      _ ≤ a*M j := mul_le_mul_of_nonneg_left (mlo j) ha.le
      _ ≤ _ := wA j i
  · intro j i
    apply (div_le_iff₀ (Kp j)).mpr
    calc
      _ ≤ B*M j := wB j i
      _ ≤ B*(v*(N j:ℝ)) := mul_le_mul_of_nonneg_left (mhi j) hB.le
      _ = _ := by ring

#print axioms boltzmann_terminal_local_limit
end KiwiLean.R007.BlockFourier
