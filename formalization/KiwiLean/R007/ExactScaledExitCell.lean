import KiwiLean.R007.ExitCapTranslation
import KiwiLean.R007.LogCell
/-! Exact identification of every integer cell of the actual logarithmic
white sheet after normalization by sqrt(N) as a translated macroscopic
cap load. This is an equality IN L² (and hence joint for any finite
stencil), not an equality in distribution of an isolated Brownian sum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open scoped ENNReal

def exitCellI (N:ℝ)(i:ℕ):Set ℝ:=Ioc ((i:ℝ)/N) (((i:ℝ)+1)/N)
def exitCellRaw (N:ℝ)(i:ℕ):ℝ→ℝ:=(exitCellI N i).indicator (fun _=>1)
theorem exitCell_meas (N:ℝ)(i:ℕ):Measurable (exitCellRaw N i):=measurable_const.indicator measurableSet_Ioc
theorem exitCell_mem (N:ℝ)(i:ℕ):MemLp (exitCellRaw N i) 2 volume:=by
  apply memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet (1:ℝ)
  exact Or.inr ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
def unitExitCell (N:ℝ)(i:ℕ):Driving:=(positive_pull_mem (exitCell_meas N i) (exitCell_mem N i)).toLp _

theorem normalized_original_cell {N:ℝ}(Np:0<N)(i:ℕ)(R:ℝ):
    (1/sqrt N) • logCell i=whiteShift (log N-R) (whiteShift R (unitExitCell N i)):=by
  rw [white_shift_composition,sub_add_cancel]
  let g:=fun x:ℝ=>x+-log N
  have G:MeasurePreserving g volume volume:=measurePreserving_add_right volume (-log N)
  have S:⇑(whiteShift (log N) (unitExitCell N i))=ᵐ[volume](unitExitCell N i) ∘ g:=Lp.coeFn_compMeasurePreserving _ G
  have U:⇑(unitExitCell N i)=ᵐ[volume]logPull (exitCellRaw N i):=MemLp.coeFn_toLp _
  have E:sqrt N=exp (log N/2):=by rw [sqrt_eq_rpow,rpow_def_of_pos Np];congr 1;ring
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (1/sqrt N) (logCell i),logCell_ae i,S,G.quasiMeasurePreserving.ae_eq_comp U] with x a b c d
  rw [a,Pi.smul_apply,smul_eq_mul,b,c,d]
  change 1/sqrt N*cellFun i x=exp ((x+ -log N)/2)*exitCellRaw N i (exp (x+ -log N))
  have C:exp (x+ -log N)=exp x/N:=by rw [exp_add,exp_neg,exp_log Np,div_eq_mul_inv]
  have C₂:exp ((x+ -log N)/2)=exp (x/2)/sqrt N:=by
    rw [show (x+ -log N)/2=x/2-log N/2 by ring,exp_sub,E]
  have seteq:exp x/N∈exitCellI N i↔exp x∈Ioc (i:ℝ) ((i:ℝ)+1):=by
    change ((_)/N<exp x/N ∧ exp x/N≤(_)/N)↔_
    rw [div_lt_div_iff_of_pos_right Np,div_le_div_iff_of_pos_right Np];rfl
  rw [C,C₂]
  by_cases h:exp x∈Ioc (i:ℝ) ((i:ℝ)+1)
  · rw [cellFun,ite_eq_left h,exitCellRaw,indicator_of_mem (seteq.mpr h),mul_one];ring
  · rw [cellFun,ite_eq_right h,exitCellRaw,indicator_of_notMem (fun p=>h (seteq.mp p)),mul_zero,mul_zero]

theorem normalized_stencil_exact {N:ℝ}(Np:0<N)(s:Finset ℕ)(w:ℕ→ℝ)(R:ℝ):
    (∑i∈s,w i • ((1/sqrt N) • logCell i))=
      whiteShift (log N-R) (whiteShift R (∑i∈s,w i • unitExitCell N i)):=by
  simp only [map_sum,map_smul,normalized_original_cell Np _ R]

theorem genuine_interior_macroscopic_cell {N R:ℝ}(i:ℕ)
    (start:exp (-R)≤(i:ℝ)/N)(last:((i:ℝ)+1)/N≤1):
    sheetSupported (Ioc 0 R) (whiteShift R (unitExitCell N i)):=by
  apply compact_exit_cap_supported (exitCell_meas N i) (exitCell_mem N i) R
  intro x out
  apply indicator_of_notMem
  intro p
  exact out ⟨start.trans_lt p.1,p.2.trans last⟩
#print axioms normalized_stencil_exact
#print axioms genuine_interior_macroscopic_cell
end KiwiLean.R007.Gaussian
