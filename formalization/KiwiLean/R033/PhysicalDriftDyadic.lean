import KiwiLean.R033.PhysicalDriftPrefix
import KiwiLean.R033.DyadWordCut
import KiwiLean.R033.DyadRowPrices
import KiwiLean.R033.CompactDecision
/-! One weighted sum of the actual dyadic maxima dominates every centered
prefix, including those cutting a row. Its conditional mean is of order
2^(-J/2) for the H=2^J edge window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def driftScale (J i:ℕ):ℝ:=if i<J then (2:ℝ)^J else (2:ℝ)^i
lemma driftScale_pos (J i:ℕ):0<driftScale J i:=by unfold driftScale;split <;> positivity

def driftRow (u:ℕ→ℝ)(i:ℕ):ℝ:=runAbs (fun j=>u (firstDyadSite i+j)) (2^i*2)
def driftBudget (J N:ℕ)(u:ℕ→ℝ):ℝ:=∑i∈range N,driftRow u i/driftScale J i

theorem drift_budget_prefix (J N k:ℕ)(u:ℕ→ℝ)(kn:k≤firstDyadSite N):
    abs (pref u k)≤((2:ℝ)^J+k)*driftBudget J N u:=by
  by_cases K:k=0
  · subst k; simp only [pref,range_zero,sum_empty,abs_zero,Nat.cast_zero,add_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _=>div_nonneg (runAbs_nonneg _ _) (driftScale_pos J i).le)
  let ex:∃l:ℕ,k≤firstDyadSite l:=⟨N,kn⟩
  let l:=Nat.find ex
  have ln:l≤N:=Nat.find_min' ex kn
  have kl:k≤firstDyadSite l:=Nat.find_spec ex
  have B:=dyad_run_cost u (s:=1) (by norm_num) l
  simp only [one_pow,one_mul] at B
  apply ((pref_le_runAbs u kl).trans B).trans
  have hscale(i:ℕ)(hi:i∈range l):driftScale J i≤(2:ℝ)^J+k:=by
    unfold driftScale
    split
    · exact le_add_of_nonneg_right (Nat.cast_nonneg k)
    · have h:=Nat.find_min ex (mem_range.mp hi)
      have pow:0<(2:ℕ)^i:=by positivity
      have q:(2:ℕ)^i≤k:=by
        simp only [not_le,firstDyadSite] at h;omega
      have q':(2:ℝ)^i≤k:=by exact_mod_cast q
      linarith only [q',pow_nonneg (by norm_num:0≤(2:ℝ)) J]
  have point : (∑i∈range l,driftRow u i)≤∑i∈range l,(((2:ℝ)^J+k)*(driftRow u i/driftScale J i)):=by
    apply sum_le_sum
    intro i hi
    have nz:0≤driftRow u i:=runAbs_nonneg _ _
    have H:=mul_le_mul_of_nonneg_right (hscale i hi) (div_nonneg nz (driftScale_pos J i).le)
    exact (by field_simp [ne_of_gt (driftScale_pos J i)] : driftScale J i*(driftRow u i/driftScale J i)=driftRow u i).ge.trans H
  apply point.trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono ln)
      (fun i _ _=>div_nonneg (runAbs_nonneg _ _) (driftScale_pos J i).le)) (by positivity)

def driftBudgetSplit {Y:Type*}(f:ℕ→Y→ℝ)(J N:ℕ)(y:Y):ℝ:=
    (∑i∈range J,f i y)/(2:ℝ)^J+∑i∈Finset.Ico J N,f i y/(2:ℝ)^i

theorem drift_split_eq (J N:ℕ)(hn:J≤N)(u:ℕ→ℝ):
    driftBudget J N u=driftBudgetSplit (fun i v=>driftRow v i) J N u:=by
  unfold driftBudget driftBudgetSplit
  rw [←sum_range_add_sum_Ico (fun i=>driftRow u i/driftScale J i) hn,Finset.sum_div]
  congr 1
  · apply sum_congr rfl;intro i hi;simp [driftScale,mem_range.mp hi]
  · apply sum_congr rfl;intro i hi;simp [driftScale,not_lt.mpr (Finset.mem_Ico.mp hi).1]

theorem drift_budget_conditional_mean {Y:Type*}[MeasurableSpace Y](W:Measure Y)(A:Set Y)
    (f:ℕ→Y→ℝ){C:ℝ}(cp:0≤C)(J N:ℕ)(hn:J≤N)
    (I:∀i,i<N→Integrable (f i) W)
    (P:∀i,i<N→((∫y in A,f i y ∂W)/W.real A)^2≤C*(2*(2:ℝ)^i)):
    Integrable (driftBudgetSplit f J N) W ∧
    (∫y in A,driftBudgetSplit f J N y ∂W)/W.real A≤
      (sqrt C*sqrt 2/(sqrt 2-1)+sqrt C*sqrt 2/(1-(sqrt 2)⁻¹))*((sqrt 2)⁻¹)^J :=by
  have L:Integrable (fun y=>∑i∈range J,f i y) W:=integrable_finsetSum _ fun i hi=>I i ((mem_range.mp hi).trans_le hn)
  have R:Integrable (fun y=>∑i∈Finset.Ico J N,f i y/(2:ℝ)^i) W:=integrable_finsetSum _ fun i hi=>(I i (Finset.mem_Ico.mp hi).2).div_const _
  refine ⟨(L.div_const _).add R,?_⟩
  have low:=before_row_price W A f cp J (fun i hi=>I i (hi.trans_le hn)) (fun i hi=>P i (hi.trans_le hn))
  have hi:=after_row_price W A f cp J N (fun i hi=>I i (Finset.mem_Ico.mp hi).2) (fun i hi=>P i (Finset.mem_Ico.mp hi).2)
  have e:((sqrt 2:ℝ)^J)/(2:ℝ)^J=((sqrt 2)⁻¹)^J:=by
    rw [←sqrt_two_pow_sq J,inv_pow];field_simp
  unfold driftBudgetSplit
  rw [integral_add (L.div_const _).integrableOn R.integrableOn,integral_div,add_div]
  have A1:=div_le_div_of_nonneg_right low (by positivity:(0:ℝ)≤(2:ℝ)^J)
  rw [mul_div_assoc,e] at A1
  have A2: (∫y in A,∑i∈range J,f i y ∂W)/(2:ℝ)^J/W.real A =
      ((∫y in A,∑i∈range J,f i y ∂W)/W.real A)/(2:ℝ)^J:=by ring
  rw [A2]
  exact (add_le_add A1 hi).trans_eq (by ring)

theorem conditional_positive_drift_dyadic {Y:Type*}[MeasurableSpace Y](W:Measure Y)[IsFiniteMeasure W]
    {A:Set Y}(ma:MeasurableSet A)(u:Y→ℕ→ℝ)(J N n:ℕ)(hn:J≤N)
    (hsize:2^J≤n)(ncap:n≤firstDyadSite N){C μ:ℝ}(cp:0≤C)(mp:0<μ)
    (I:∀i,i<N→Integrable (fun y=>driftRow (u y) i) W)
    (P:∀i,i<N→((∫y in A,driftRow (u y) i ∂W)/W.real A)^2≤C*(2*(2:ℝ)^i)):
    W.real (A∩{y|∃x∈Icc (exp (-1/(Nat.cast (2^J:ℕ):ℝ))) 1,(kac n (fun j=>μ+u y j)).eval x≤0})/W.real A≤
      ((sqrt C*sqrt 2/(sqrt 2-1)+sqrt C*sqrt 2/(1-(sqrt 2)⁻¹))/(μ/8))*((sqrt 2)⁻¹)^J :=by
  let f:=fun i y=>driftRow (u y) i
  let B:=driftBudgetSplit f J N
  obtain ⟨int,D⟩:=drift_budget_conditional_mean W A f cp J N hn I P
  have nonneg(y:Y):0≤B y:=by
    unfold B driftBudgetSplit f
    exact add_nonneg (div_nonneg (sum_nonneg fun i _=>runAbs_nonneg ..) (by positivity))
      (sum_nonneg fun i _=>div_nonneg (runAbs_nonneg ..) (by positivity))
  have incl:A∩{y|∃x∈Icc (exp (-1/(Nat.cast (2^J:ℕ):ℝ))) 1,(kac n (fun j=>μ+u y j)).eval x≤0}⊆A∩{y|μ/8≤B y}:=by
    rintro y ⟨ay,x,xmem,bad⟩
    refine ⟨ay,?_⟩
    by_contra! h
    change ¬ μ/8≤B y at h
    have hlt:B y<μ/8:=lt_of_not_ge h
    have bound(k:ℕ)(hk:k≤n):abs (pref (u y) k)≤μ/8*((Nat.cast (2^J:ℕ):ℝ)+k):=by
      have Q:=drift_budget_prefix J N k (u y) (hk.trans ncap)
      rw [drift_split_eq J N hn] at Q
      change abs (pref (u y) k)≤((2:ℝ)^J+k)*B y at Q
      exact Q.trans ((mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans_eq (by push_cast;ring))
    have lo:exp (-1/(Nat.cast (2^J:ℕ):ℝ))≤x:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using xmem.1
    exact (not_lt_of_ge bad) (physical_drift_prefix (H:=2^J) (by positivity) hsize (u y) mp lo xmem.2 bound)
  have M:=conditional_markov_real W ma nonneg int (show 0<μ/8 by positivity)
  exact ((div_le_div_of_nonneg_right (measureReal_mono incl (measure_ne_top W _)) measureReal_nonneg).trans M).trans
    ((div_le_div_of_nonneg_right D (by positivity)).trans_eq (by ring))

#print axioms conditional_positive_drift_dyadic
end KiwiLean.R033
