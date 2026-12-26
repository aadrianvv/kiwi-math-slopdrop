import KiwiLean.R007.OrdinaryMacroMinStrip
import KiwiLean.R007.OrdinaryHybridAmplitude
import KiwiLean.R007.OrdinaryTrueExitKernel
/-! An actual thermal reserve of the original finite sign experiment:
below every retained cut all of its cells have the same weight. Orthogonality
is exact in logarithmic white noise; a single interval supplies uniformly
positive normalized variance, independent of how many cuts are observed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

def finiteCellLoad (s:Finset ℕ)(a:ℕ→ℝ):Driving:=∑i∈s,a i • logCell i

theorem finite_cell_probe (s:Finset ℕ)(a:ℕ→ℝ)(j:ℕ):
    ⟪finiteCellLoad s a,logCell j⟫=(if j∈s then a j else 0):=by
  simp only [finiteCellLoad,sum_inner,real_inner_smul_left,logCell_inner]
  simp [mul_ite]

theorem finite_cell_reserve (s t:Finset ℕ)(a b:ℕ→ℝ)(st:t⊆s)(agree:∀i∈t,a i=b i):
    ⟪finiteCellLoad s a,finiteCellLoad t b⟫=‖finiteCellLoad t b‖^2:=by
  rw [←real_inner_self_eq_norm_sq]
  unfold finiteCellLoad at *
  rw [inner_sum,inner_sum]
  apply sum_congr rfl;intro i hi
  simp only [real_inner_smul_right]
  change b i*⟪finiteCellLoad s a,logCell i⟫=b i*⟪finiteCellLoad t b,logCell i⟫
  rw [finite_cell_probe,finite_cell_probe,ite_eq_left (st hi),ite_eq_left hi,agree i hi]

theorem finite_cell_energy (s:Finset ℕ)(a:ℕ→ℝ):
    ‖finiteCellLoad s a‖^2=∑i∈s,(a i)^2:=by
  rw [←real_inner_self_eq_norm_sq]
  change ⟪finiteCellLoad s a,∑i∈s,a i • logCell i⟫=_
  rw [inner_sum]
  apply sum_congr rfl;intro i hi
  rw [real_inner_smul_right,finite_cell_probe,ite_eq_left hi,pow_two]

theorem true_common_macro_reserve {m:ℕ}(hm:0<m){M r:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)
    (rp:0<r)(big:4<(m:ℝ)*r^2)(s:Finset ℕ)(mem:∀j∈s,j∈Finset.Icc 1 m)
    (low:∀j∈s,r*((m:ℝ)+1)≤j):
    (s.card:ℝ)*(exp (-(1/2:ℝ))*r)^2≤‖finiteCellLoad s (hybridReserveCoeff m M)‖^2:=by
  rw [finite_cell_energy,show (s.card:ℝ)*(exp (-(1/2:ℝ))*r)^2=∑_j∈s,(exp (-(1/2:ℝ))*r)^2 by simp]
  apply sum_le_sum;intro j hj
  have H:=Finset.mem_Icc.mp (mem j hj)
  obtain ⟨⟨b,i⟩,eq⟩:=(cellAddress_range hm j).mpr H
  change packetStart b+i.val=j at eq
  have a:=physical_hybrid_coincide M b i
  have inWindow:r*((m:ℝ)+1)≤packetStart b+i.val:=by simpa only [←Nat.cast_add,eq] using low j hj
  have late:=macroscopic_packet_is_late hm b i rp big inWindow
  have heat:=hybrid_heat_pos mp b i.val
  have bound:=hybrid_heat_cap hm mp lim b i.isLt
  have sd:= (exp_le_exp.mpr (by linarith only [bound]:-(1/2:ℝ)≤ -(hybridHeat M b i.val)/2)).trans (cell_sandwich heat).1
  have gain:r≤hybridGain b i:=by
    simp only [hybridGain,ite_eq_right late]
    exact (le_div_iff₀ (by positivity)).mpr inWindow
  unfold hybridReserveCoeff
  rw [←eq,a.1,a.2]
  exact pow_le_pow_left₀ (mul_nonneg (exp_pos _).le rp.le) (mul_le_mul sd gain rp.le (cell_sd_positive heat).le) 2
#print axioms true_common_macro_reserve
end KiwiLean.R007.Gaussian
