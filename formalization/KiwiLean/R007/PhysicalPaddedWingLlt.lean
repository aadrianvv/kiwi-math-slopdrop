import KiwiLean.R007.PaddedWingLocal
import KiwiLean.R007.EarlyWingCoupling
/-! Full local asymptotics for the literal q=e^(-1/M) wing beginning
with *any* positive weight, in particular 1. No lower macroscopic
cutoff and no assumptions on the first geometric success probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem padded_boltzmann_lattice_local_limit (κ:ℕ→Measure ℕ)[∀j,IsProbabilityMeasure (κ j)]
    (N k n:ℕ→ℕ) (M:ℕ→ℝ) (hM:∀j,0<M j)
    (hN:∀j,1≤N j) (hdiv:Tendsto N atTop atTop)
    {u v B ξ:ℝ} (hu:0<u) (hv:0<v) (_hB:0<B)
    (mlo:∀j,u*(N j:ℝ)≤M j) (mhi:∀j,M j≤v*(N j:ℝ))
    (finish:∀j,((k j+2*N j:ℕ):ℝ)≤B*M j) :
    let b (j:ℕ):= k j+1
    let p (j:ℕ) (i:Fin (2*N j)):=geomSuccess (boltzTilt (M j) (hM j)) (k j+i.val)
    let s (j:ℕ):=terminalSd (N j) (b j) (p j)
    (∀j,Integrable (fun x:ℕ=>(x:ℝ)) (κ j)) →
    Tendsto (fun j=>(∫x,(x:ℝ) ∂κ j)/s j) atTop (𝓝 0) →
    Tendsto (fun j=>(2*chargeMean (b j) (p j)-(n j:ℝ))/s j) atTop (𝓝 ξ) →
    Tendsto (fun j=>s j*(sumChargeLaw (doubleChargeLaw (chargeLaw (b j) (p j))) (κ j)).real {n j})
      atTop (𝓝 ((Real.sqrt (2:ℝ))⁻¹*(Real.sqrt (2*Real.pi)*Real.exp (-(ξ/Real.sqrt 2)^2/2))/(2*Real.pi))) := by
  intro b p s im small shift
  have Kp j:0<(N j:ℝ):=by exact_mod_cast (show 0<N j by have:=hN j;omega)
  let W(j:ℕ)(i:Fin (2*N j)):ℝ:=((b j:ℝ)+i.val)
  let h(j:ℕ)(i:Fin (2*N j)):ℝ:=W j i/M j
  have W0 j i:0<W j i:=by dsimp [W,b];positivity
  have h0 j i:0<h j i:=div_pos (W0 j i) (hM j)
  have wB j (i:Fin (2*N j)): W j i≤B*M j:=by
    refine le_trans ?_ (finish j)
    dsimp [W,b];exact_mod_cast (show k j+1+i.val≤k j+2*N j by omega)
  have hb j i:h j i≤B:=(div_le_iff₀ (hM j)).mpr (wB j i)
  have PS j i: p j i=expSuccess (h j i) (h0 j i):=by
    apply Subtype.ext
    change 1-Real.exp (-1/M j)^(k j+i.val+1)=1-Real.exp (-(W j i/M j))
    rw [←Real.exp_nat_mul];congr 2;dsimp [W,b];push_cast;ring
  have G j i:1≤h j i/(p j i:ℝ) ∧ h j i/(p j i:ℝ)≤Real.exp B:=by
    rw [PS j i];exact weight_to_success_bounds _ (h0 j i) (hb j i)
  have SR j i:scaleWeights (N j) (b j) i/(p j i:ℝ) = (M j/(N j:ℝ))*(h j i/(p j i:ℝ)):=by
    dsimp [scaleWeights,h,W];field_simp [(hM j).ne']
  have mL j:u≤M j/(N j:ℝ):=(le_div_iff₀ (Kp j)).mpr (mlo j)
  have mU j:M j/(N j:ℝ)≤v:=(div_le_iff₀ (Kp j)).mpr (mhi j)
  apply padded_wing_local_limit κ N b n p hN hdiv (fun j i=>geomSuccess_ne_zero _ _)
    (ρ:=Real.exp (-B)) (a:=u) (B:=v*Real.exp B) (Real.exp_pos _) hu (mul_pos hv (Real.exp_pos _)) _ _ _ im small shift
  · intro j i;rw [PS j i]
    change Real.exp (-B)≤1-(1-Real.exp (-h j i))
    rw [sub_sub_cancel];exact Real.exp_le_exp.mpr (neg_le_neg (hb j i))
  · intro j i;rw [SR];exact (mL j).trans (le_mul_of_one_le_right (div_nonneg (hM j).le (Kp j).le) (G j i).1)
  · intro j i;rw [SR]
    exact mul_le_mul (mU j) (G j i).2 ((by norm_num : (0:ℝ)≤1).trans (G j i).1) hv.le

#print axioms padded_boltzmann_lattice_local_limit
end KiwiLean.R007.BlockFourier
