import KiwiLean.R007.TerminalArcs
import KiwiLean.R007.GeometricRow
/-! An arbitrary finite-vector mark only introduces a bounded total
square perturbation of the lattice frequencies. This leaves both
Fourier arc estimates valid, hence allows inversion BEFORE dropping
any original path marks or any original weighted-area cells. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology

theorem sine_perturb_sq (x q:ℝ):sin x^2/2-q^2≤sin (x+q)^2:=by
  have H:=abs_sin_sub_sin_le x (x+q)
  rw [show x-(x+q)=-q by ring,abs_neg] at H
  have T:=sq_le_sq.mpr H
  nlinarith only[T,sq_nonneg (sin x-2*sin (x+q))]

theorem perturbed_sine_energy (N b:ℕ)(hN:1≤N)(t:ℝ)(ny:|t|≤Real.pi/2)(e:Fin (2*N)→ℝ):
    (N:ℝ)/32*min 1 (((N:ℝ)*|t|)^2)-(∑i,e i^2)
      ≤∑i:Fin (2*N),sin (((b:ℝ)+i.val)*t+e i)^2:=by
  let w:=fun i:Fin (2*N)=>sin (((b:ℝ)+i.val)*t)^2
  have en:(N:ℝ)/16*min 1 (((N:ℝ)*|t|)^2)≤∑i,w i:=by
    have H:=consecutive_sine_energy N hN ((b:ℝ)*|t|) |t| (abs_nonneg _) ny
    refine H.trans_eq ?_
    rw [←Fin.sum_univ_eq_sum_range (fun j:ℕ=>sin ((b:ℝ)*|t|+(j:ℝ)*|t|)^2) (2*N)]
    apply sum_congr rfl;intro i _
    change sin ((b:ℝ)*|t|+(i.val:ℝ)*|t|)^2=sin (((b:ℝ)+i.val)*t)^2
    rw [←add_mul]
    rcases le_or_gt 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,mul_neg,sin_neg,neg_sq]
  have P:=sum_le_sum (s:=univ) (fun i _=>sine_perturb_sq (((b:ℝ)+i.val)*t) (e i))
  rw [sum_sub_distrib,←sum_div] at P
  change _≤∑i:Fin (2*N),sin (((b:ℝ)+i.val)*t+e i)^2
  dsimp only[w] at en;linarith only[en,P]

theorem centred_geom_norm (p:unitInterval)(hp:p≠0)(t:ℝ):
    ‖geoCF p (2*t)‖=‖geomPhi (1-(p:ℝ)) t‖:=by
  have hx(n:ℕ):phase (2*t*centeredGeo p n)=phase (-(2*t)*geoMean p)*(phase (2*t))^n:=by
    rw [←phase_pow];unfold centeredGeo phase
    rw [←Complex.exp_add];congr 1;push_cast;ring
  unfold geoCF;simp_rw [hx];rw [integral_const_mul,integral_geom_phase p hp,norm_mul,norm_phase,one_mul]

/-- Dominates the true centred Boltzmann characteristic with the whole
vector mark still present. No independence of marks from the area. -/
theorem weighted_marked_arc (N b:ℕ)(hN:1≤N)(p:Fin (2*N)→unitInterval)(hp:∀i,p i≠0)
    {ρ:ℝ}(hr:0≤ρ)(floor:∀i,ρ≤1-(p i:ℝ))(t:ℝ)(ny:|t|≤Real.pi/2)(e:Fin (2*N)→ℝ):
    ‖∫z,phase (centeredStatistic p (fun i=>2*(((b:ℝ)+i.val)*t+e i)) z) ∂blockLaw p‖
      ≤exp ((ρ/2)*(∑i,e i^2)-(ρ*(N:ℝ)/64)*min 1 (((N:ℝ)*|t|)^2)):=by
  let w:=fun i:Fin (2*N)=>((b:ℝ)+i.val)*t+e i
  have H:=weighted_centered_characteristic p (fun i=>2*w i) 1
  simp only [one_mul] at H
  change ‖∫z,phase (centeredStatistic p (fun i=>2*w i) z) ∂blockLaw p‖≤_
  rw [H,Complex.norm_prod]
  calc _≤∏i,exp (-(ρ/2)*sin (w i)^2):=by
          apply prod_le_prod₀ (fun i _=>norm_nonneg _);intro i _
          rw [centred_geom_norm _ (hp i)]
          have A:=geomPhi_norm_le (1-(p i:ℝ)) (w i) (sub_nonneg.mpr (p i).property.2)
            (by linarith only[geoP_pos (p i) (hp i)])
          exact A.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only[floor i]) (sq_nonneg _)))
       _=exp (-(ρ/2)*∑i,sin (w i)^2):=by rw[mul_sum,exp_sum]
       _≤_:=by
          apply exp_le_exp.mpr
          have E:=mul_le_mul_of_nonneg_left (perturbed_sine_energy N b hN t ny e) hr
          dsimp only[w];linarith only[E]

#print axioms weighted_marked_arc
end KiwiLean.R007.BlockFourier.MacroBridge
