import KiwiLean.S0003.PoincareVarianceRead
import KiwiLean.S0003.RellichOverlapEnergy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic
/-! Unnormalized Nash interpolation on a finite overlapping cover. The
centering constants may be arbitrary and the cover need not be disjoint;
only its actual lower cell masses and pointwise multiplicity count. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory Filter
open scoped Classical
variable {X:Type*} [MeasurableSpace X]

theorem unnormalized_cell_nash (μ:Measure X) [IsFiniteMeasure μ] (f:X→ℝ) (fp:MemLp f 2 μ)
    (m v e:ℝ) (vp:0<v) (mass:v≤μ.real univ) (fit:(∫x,(f x-m)^2 ∂μ)≤e):
    (∫x,(f x)^2 ∂μ)≤e+(∫x,|f x| ∂μ)^2/v:=by
  let V:=μ.real univ
  let b:=∫x,f x ∂μ
  let I:=∫x,(f x)^2 ∂μ
  have fi:Integrable f μ:=fp.integrable (by norm_num)
  have f2:Integrable (fun x=>(f x)^2) μ:=fp.integrable_sq
  have expan:(∫x,(f x-m)^2 ∂μ)=I-2*m*b+m^2*V:=by
    rw [actual_deviation_read μ f fi f2]
    dsimp only [I,b,V]
    ring
  have posV:0<V:=vp.trans_le mass
  have a : I≤e+b^2/V:=by
    rw [expan] at fit
    suffices h : (I-e)*V ≤ b^2 by
      have h' := (le_div_iff₀ posV).mpr h
      linarith only [h']
    nlinarith only [mul_le_mul_of_nonneg_right fit posV.le,sq_nonneg (b-m*V)]
  have ab:b^2≤(∫x,|f x| ∂μ)^2:=by
    rw [←sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2
  exact a.trans (add_le_add le_rfl (by
    calc
      b^2/V ≤ (∫x,|f x| ∂μ)^2/V := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) vp mass))

theorem finite_cells_nash {ι:Type*} (μ:Measure X) [IsFiniteMeasure μ]
    (A:Finset ι) (U:ι→Set X) (meas:∀i∈A,MeasurableSet (U i))
    (cover:∀x,∃i∈A,x∈U i) (k:ℕ) (mult:∀x,(A.filter fun i=>x∈U i).card≤k)
    (v:ℝ) (vp:0<v) (mass:∀i∈A,v≤μ.real (U i)) (f h:X→ℝ)
    (fp:MemLp f 2 μ) (hi:Integrable h μ) (hn:∀x,0≤h x) {P:ℝ} (pn:0≤P)
    (fit:∀i∈A,∃m:ℝ,(∫x in U i,(f x-m)^2 ∂μ)≤P*(∫x in U i,h x ∂μ)):
    (∫x,(f x)^2 ∂μ)≤P*k*(∫x,h x ∂μ)+((k:ℝ)/v)*(∫x,|f x| ∂μ)^2 := by
  classical
  let I:=∫x,|f x| ∂μ
  let b:=fun i=>∫x in U i,|f x| ∂μ
  have ab:Integrable (fun x=>|f x|) μ:=(fp.integrable (by norm_num)).abs
  have bn (i:ι):0≤b i:=integral_nonneg (fun _=>abs_nonneg _)
  have upper (i:ι):b i≤I:=setIntegral_le_integral ab (ae_of_all _ (fun _=>abs_nonneg _))
  have sub:(∫x,(f x)^2 ∂μ)≤∑i∈A,∫x in U i,(f x)^2 ∂μ:=by
    let g:=fun i=>(U i).indicator (fun x=>(f x)^2)
    have gi:∀i∈A,Integrable (g i) μ:=fun i a=>fp.integrable_sq.indicator (meas i a)
    have eq:(∑i∈A,∫x in U i,(f x)^2 ∂μ)=∫x,∑i∈A,g i x ∂μ:=by
      rw [integral_finsetSum A gi]
      exact Finset.sum_congr rfl fun i a=>(integral_indicator (meas i a)).symm
    rw [eq]
    apply integral_mono fp.integrable_sq (integrable_finsetSum A gi)
    intro x
    obtain ⟨i,ia,xi⟩:=cover x
    have gn (j:ι):0≤g j x:=indicator_nonneg (fun _ _=>sq_nonneg _) _
    exact (le_of_eq (indicator_of_mem xi _).symm).trans (Finset.single_le_sum (f:=fun j=>g j x)
      (fun j _=>gn j) ia)
  have per (i:ι) (a:i∈A): (∫x in U i,(f x)^2 ∂μ)≤P*(∫x in U i,h x ∂μ)+(I/v)*b i:=by
    obtain ⟨m,fit'⟩:=fit i a
    have v':v≤(μ.restrict (U i)).real univ:=by simpa only [measureReal_restrict_apply_univ] using mass i a
    have e:=unnormalized_cell_nash (μ.restrict (U i)) f (fp.restrict (U i)) m v _ vp v' fit'
    apply e.trans (add_le_add le_rfl ?_)
    change (b i)^2/v≤I/v*b i
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right vp,pow_two]
    exact mul_le_mul_of_nonneg_right (upper i) (bn i)
  apply sub.trans ((Finset.sum_le_sum per).trans ?_)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have en:=finite_overlap_energy μ A U meas mult h hi hn
  have l1:=finite_overlap_energy μ A U meas mult (fun x=>|f x|) ab (fun x=>abs_nonneg _)
  have ni:0≤I:=integral_nonneg (fun _=>abs_nonneg _)
  calc
    _ ≤ P*((k:ℝ)*(∫x,h x ∂μ))+(I/v)*((k:ℝ)*I) :=
      add_le_add (mul_le_mul_of_nonneg_left en pn) (mul_le_mul_of_nonneg_left l1 (div_nonneg ni vp.le))
    _ = _ := by dsimp only [I];ring

#print axioms unnormalized_cell_nash
#print axioms finite_cells_nash
end KiwiLean.S0003
