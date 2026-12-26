import KiwiLean.R007.ExactMarkedFourierArc
import KiwiLean.R007.ExactMarkedLatticeInversion
import KiwiLean.R007.ChargeKernel
/-! Bind the perturbed arc to the true joint characteristic of each
path mark and the original integer area. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open KiwiLean.R404 (latticePhase norm_latticePhase)
open scoped Topology

theorem mix_measurable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[SFinite μ]
    (Q:Ω→ℕ)(F:Ω→ℂ)(n:ℕ)(qm:Measurable Q)(fm:Measurable F):
    Measurable (mixedIntegrand μ Q F n):=by
  let H:=fun (t:ℝ)(z:Ω)=>F z*(latticePhase t (Q z)*latticePhase (-t) n)
  have hm:Measurable (Function.uncurry H):=by unfold H Function.uncurry latticePhase;fun_prop
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem mix_mark_bound {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (Q:Ω→ℕ)(F:Ω→ℂ)(n:ℕ)(B:ℝ)(fb:∀z,‖F z‖≤B)(t:ℝ):‖mixedIntegrand μ Q F n t‖≤B:=by
  apply (norm_integral_le_of_norm_le_const (C:=B) (ae_of_all _ ?_)).trans
  · simp
  · intro z;simpa only[norm_mul,norm_latticePhase,mul_one] using fb z

theorem centered_charge_link {w:ℕ}(b n:ℕ)(p:Fin w→unitInterval)(v:Fin w→ℝ)(t:ℝ):
    mixedIntegrand (blockLaw p) (blockCharge b) (fun z=>phase (centeredStatistic p v z)) n t
    =phase (t*(chargeMean b p-(n:ℝ)))*
      ∫z,phase (centeredStatistic p (fun i=>v i+t*((b:ℝ)+i.val)) z) ∂blockLaw p:=by
  have addP (a c:ℝ):phase (a+c)=phase a*phase c:=by simp [phase,add_mul,Complex.exp_add]
  have LP(r:ℝ)(k:ℕ):latticePhase r k=phase (r*(k:ℝ)):=by unfold phase latticePhase;push_cast;ring_nf
  unfold mixedIntegrand;rw [←integral_const_mul]
  apply integral_congr_ae;apply ae_of_all;intro z
  dsimp only
  simp only [LP,←addP]
  apply congrArg phase
  have row:centeredStatistic p (fun i=>v i+t*((b:ℝ)+i.val)) z=
       centeredStatistic p v z+t*centeredStatistic p (fun i=>(b:ℝ)+i.val) z:=by
    unfold centeredStatistic
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
  rw[row,charge_center];ring

theorem actual_marked_envelope (N b n:ℕ)(np:1≤N)(p:Fin (2*N)→unitInterval)(hp:∀i,p i≠0)
    {ρ:ℝ}(rp:0≤ρ)(floor:∀i,ρ≤1-(p i:ℝ))(v:Fin (2*N)→ℝ)(θ:ℝ)(ny:|θ|≤Real.pi):
    ‖mixedIntegrand (blockLaw p) (blockCharge b) (fun z=>phase (centeredStatistic p v z)) n θ‖
      ≤exp ((ρ/8)*(∑i,v i^2)-(ρ*(N:ℝ)/64)*min 1 (((N:ℝ)*|θ|/2)^2)):=by
  have K:=weighted_marked_arc N b np p hp rp floor (θ/2)
     (by rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ))];exact div_le_div_of_nonneg_right ny (by norm_num))
     (fun i=>v i/2)
  rw [centered_charge_link,norm_mul,norm_phase,one_mul]
  have L:(fun i:Fin (2*N)=>2*(((b:ℝ)+i.val)*(θ/2)+v i/2))=(fun i=>v i+θ*((b:ℝ)+i.val)):=by funext i;ring
  rw [L] at K
  refine K.trans_eq ?_;congr 1
  rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ)),show (∑i:Fin (2*N),(v i/2)^2)=(∑i,v i^2)/4 by
    rw [sum_div];apply sum_congr rfl;intro i _;ring]
  ring

#print axioms actual_marked_envelope
end KiwiLean.R007.BlockFourier.MacroBridge
