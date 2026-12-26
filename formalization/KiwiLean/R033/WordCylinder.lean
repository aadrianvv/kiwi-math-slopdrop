import KiwiLean.R033.WordStrings
import KiwiLean.R033.FiniteKacWitness
import Mathlib.MeasureTheory.Measure.Support
/-! Genuine positive probability of an open support cylinder at every
sufficiently large even length, end to end. Coefficients need not have
atoms at the two support values and no symmetry of the law is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

theorem finiteKac_word (l:List ℝ) (x:ℝ):
    finiteKac l.length l.get x=evalWord l x:=by
  induction l with
  | nil=>simp [finiteKac,evalWord]
  | cons a l ih=>
    change (∑j:Fin (l.length+1),(a::l).get j*x^j.val)=a+x*evalWord l x
    rw [Fin.sum_univ_succ]
    change a*x^0+∑j:Fin l.length,l.get j*x^(j.val+1)=a+x*evalWord l x
    rw [←ih]
    simp only [finiteKac,pow_zero,mul_one,pow_succ,←mul_assoc,←Finset.sum_mul];ring

theorem finiteKac_coefficient_bound (n:ℕ) (u v:Fin n→ℝ) {x B e:ℝ}
    (b:1≤B) (rad:|x|≤B) (e0:0≤e) (h:∀j,|u j-v j|≤e):
    |finiteKac n u x-finiteKac n v x|≤e*((n:ℝ)*B^n):=by
  unfold finiteKac;rw [←sum_sub_distrib]
  calc
    _ ≤ ∑j:Fin n,|u j*x^j.val-v j*x^j.val|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_:Fin n,e*B^n:=by
      apply sum_le_sum;intro j _
      rw [←sub_mul,abs_mul,abs_pow]
      exact mul_le_mul (h j) ((pow_le_pow_left₀ (abs_nonneg _) rad j.val).trans (pow_le_pow_right₀ b j.isLt.le))
        (pow_nonneg (abs_nonneg _) _) e0
    _ = _ :=by simp;ring

theorem positive_iid_prefix_cylinder (ν:Measure ℝ) [IsProbabilityMeasure ν]
    {a c:ℝ} (ha:0<a) (ca:c<a) (sa:a∈ν.support) (sc:c∈ν.support):
    ∃δ κ:ℝ,0<δ ∧ 0<κ ∧ ∃N:ℕ,∀n,N≤n→
    0<(Measure.pi (fun _:Fin (2*n)=>ν)).real {u|∀x:ℝ,|x|≤1+δ→κ*evenMass n x≤finiteKac (2*n) u x}:=by
  classical
  obtain ⟨δ,κ,hd,hk,N,H⟩:=two_letter_support_strings ha ca
  refine ⟨δ,κ/2,hd,half_pos hk,max N 1,?_⟩
  intro n hn
  obtain ⟨l,len,L,G⟩:=H n ((le_max_left _ _).trans hn)
  have pick (m:ℕ) (lm:l.length=m):∃v:Fin m→ℝ,(∀i,v i∈ν.support) ∧ ∀x,finiteKac m v x=evalWord l x:=by
    subst m
    refine ⟨l.get,?_,finiteKac_word l⟩
    intro i
    rcases L _ (List.get_mem l i) with e|e
    · exact e.symm ▸ sa
    · exact e.symm ▸ sc
  obtain ⟨v,pv,ev⟩:=pick _ len
  let M:ℝ:=((2*n:ℕ):ℝ)*(1+δ)^(2*n)
  have m0:0≤M:=by dsimp only [M];positivity
  let e:=κ/(2*(1+M))
  have ep:0<e:=div_pos hk (by positivity)
  have cap:e*M≤κ/2:=by
    have B:e*(1+M)=κ/2:=by dsimp only [e];field_simp
    linarith only [B,mul_nonneg ep.le (show 0≤(1:ℝ) by norm_num)]
  let V:=Measure.pi fun _:Fin (2*n)=>ν
  let F:=Set.pi (Set.univ:Set (Fin (2*n))) (fun j=>Metric.ball (v j) e)
  have pos:0<V F:=by
    dsimp only [V,F];rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _=>((Measure.mem_support_iff_forall _).mp (pv i) _
      (Metric.ball_mem_nhds (v i) ep)).ne'))
  apply (ENNReal.toReal_pos pos.ne' (measure_ne_top V F)).trans_le
  apply measureReal_mono (h₂:=measure_ne_top V _)
  intro u hu x hx
  have near(j:Fin (2*n)):|u j-v j|≤e:=by
    have h:=hu j (Set.mem_univ _)
    change dist (u j) (v j)<e at h
    simpa only [Real.dist_eq] using h.le
  have gap:|finiteKac (2*n) u x-finiteKac (2*n) v x|≤κ/2:=
    (finiteKac_coefficient_bound (2*n) u v (by linarith only [hd]) hx ep.le near).trans cap
  have g:=G x hx;rw [←ev] at g
  have n0:1≤n:=(le_max_right _ _).trans hn
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have m:=mul_le_mul_of_nonneg_left (evenMass_first j x) hk.le
  linarith only [(abs_le.mp gap).1,g,m]
#print axioms positive_iid_prefix_cylinder
end KiwiLean.R033
