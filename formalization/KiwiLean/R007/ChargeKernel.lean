import KiwiLean.R007.LocalInversion
import KiwiLean.R007.GeometricRow
/-! Identifies the local-inversion kernel with the characteristic
function of the genuine centered terminal charge, including the
lattice target shift. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
open KiwiLean.R404 (latticePhase)

def chargeMean {d:ℕ} (b:ℕ) (p:Fin d→unitInterval) : ℝ :=
  ∑i, ((b:ℝ)+i.val)*geoMean (p i)

theorem charge_center {d:ℕ} (b:ℕ) (p:Fin d→unitInterval) (x:Fin d→ℕ) :
    centeredStatistic p (fun i=>(b:ℝ)+i.val) x = (blockCharge b x:ℝ)-chargeMean b p := by
  simp only [centeredStatistic,centeredGeo,chargeMean,blockCharge,Nat.cast_sum,Nat.cast_mul,
    Nat.cast_add,mul_sub,Finset.sum_sub_distrib]

theorem charge_center_scaled {d:ℕ} (b:ℕ) (p:Fin d→unitInterval) (x:Fin d→ℕ) (s:ℝ) :
    centeredStatistic p (fun i=>((b:ℝ)+i.val)/s) x = ((blockCharge b x:ℝ)-chargeMean b p)/s := by
  rw [←charge_center]
  unfold centeredStatistic
  rw [sum_div];apply sum_congr rfl;intro i _;ring

private theorem phase_add'' (u v:ℝ) : phase (u+v)=phase u*phase v := by
  simp [phase,add_mul,Complex.exp_add]

theorem atom_centered {d:ℕ} (b n:ℕ) (p:Fin d→unitInterval) (t s:ℝ) :
    atomIntegrand (chargeLaw b p) n (t/s) =
    phase (t*((chargeMean b p-(n:ℝ))/s)) *
      ∫ x,phase (t*centeredStatistic p (fun i=>((b:ℝ)+i.val)/s) x) ∂blockLaw p := by
  rw [atomIntegrand,chargeLaw_char,←integral_mul_const,←integral_const_mul]
  apply integral_congr_ae; apply ae_of_all; intro x
  have K : latticePhase (-(t/s)) n=phase ((-(t/s))*(n:ℝ)) := by
    unfold phase latticePhase;push_cast;ring_nf
  dsimp only
  rw [K,←phase_add'',←phase_add'',charge_center_scaled]
  congr 1; ring

theorem central_atom_characteristic {d:ℕ→ℕ} (b n:ℕ→ℕ) (p:∀k,Fin (d k)→unitInterval) (s:ℕ→ℝ)
    (hd:Tendsto (fun k=>(chargeMean (b k) (p k)-(n k:ℝ))/s k) atTop (𝓝 0))
    (hc:∀t,Tendsto (fun k=>∫ x,phase (t*centeredStatistic (p k)
      (fun i=>((b k:ℝ)+i.val)/s k) x) ∂blockLaw (p k))
      atTop (𝓝 (Real.exp (-(t^2/2)):ℂ))) (t:ℝ) :
    Tendsto (fun k=>(atomIntegrand (chargeLaw (b k) (p k)) (n k) (t/s k)).re) atTop
      (𝓝 (Real.exp (-(1/2:ℝ)*t^2))) := by
  simp_rw [atom_centered]
  have C : Continuous phase := by unfold phase; fun_prop
  have ht : Tendsto (fun k=>phase (t*((chargeMean (b k) (p k)-(n k:ℝ))/s k)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def,mul_zero,show phase 0=1 by simp [phase]] using C.continuousAt.tendsto.comp (hd.const_mul t)
  have H := Complex.continuous_re.continuousAt.tendsto.comp (ht.mul (hc t))
  simpa only [Function.comp_def,one_mul,Complex.ofReal_re,show -(t^2/2)=-(1/2:ℝ)*t^2 by ring] using H

#print axioms atom_centered
#print axioms central_atom_characteristic
end KiwiLean.R007.BlockFourier
