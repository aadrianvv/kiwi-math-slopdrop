import KiwiLean.R007.GaussianBlockPrice
/-! Multiplicative lower price for a *tightening* on a whole arbitrary
finite family of shells, with no Cameron-Martin formula. The barriers
outside a shell can already be negative. Valid for singular Gaussian
measures, countable tests and every event probability including zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

theorem finite_tighten {Ω ι T:Type}[MeasurableSpace Ω][Countable ι]
    {P:Measure Ω}[IsProbabilityMeasure P]{X:T→Ω→ℝ}(G:IsGaussianProcess X P)
    (m:∀i,Measurable (X i))(cen:∀i,(∫z,X i z ∂P)=0)(pos:∀i j,0≤cov[X i,X j;P])
    (t:ι→T)(k:ι→ℝ)(zone:ι→ℕ)(e:ℕ→ℝ)(n:ℕ)
    (hk:∀i,zone i<n→0≤k i)(he:∀j<n,e j∈Set.Icc 0 1)
    {p:ℝ}(pp:0<p)(floor:∀j<n,p≤P.real {z|∀i:{i//zone i=j},X (t i) z≤ -1}):
    exp (log p*(∑j∈range n,e j))*P.real {z|∀i,X (t i) z≤k i}≤
      P.real {z|∀i,X (t i) z≤k i-if zone i<n then e (zone i) else 0}:=by
  let d:=fun (r:ℕ)(i:ι)=>if zone i<r then e (zone i) else 0
  let E:=fun r:ℕ=>{z|∀i,X (t i) z≤k i-d r i}
  have step(r:ℕ)(rn:r<n):exp (log p*e r)*P.real (E r)≤P.real (E (r+1)):=by
    let A:={z|∀i:{i//zone i≠r},X (t i) z≤k i-d r i}
    let B:=fun v:ℝ=>{z|∀i:{i//zone i=r},X (t i) z≤k i+v}
    have old:E r=A∩ B 0:=by
      ext z;constructor
      · intro w
        exact ⟨fun i=>w i,fun i=>by simpa only [d,i.property,lt_irrefl,ite_false,sub_zero,add_zero] using w i⟩
      · rintro ⟨a,b⟩ i
        by_cases hi:zone i=r
        · simpa only [d,hi,lt_irrefl,ite_false,sub_zero,add_zero] using b ⟨i,hi⟩
        · exact a ⟨i,hi⟩
    have unchanged(i:ι)(ne:zone i≠r):d (r+1) i=d r i:=by
      by_cases h:zone i<r
      · simp only [d,ite_eq_left h,ite_eq_left (show zone i<r+1 by omega)]
      · simp only [d,ite_eq_right h,ite_eq_right (show ¬zone i<r+1 by omega)]
    have changed(i:ι)(h:zone i=r):d (r+1) i=e r:=by simp [d,h]
    have new:E (r+1)=A∩ B (-e r):=by
      ext z;constructor
      · intro w
        exact ⟨fun i=>by simpa only [←unchanged i i.property] using w i,
          fun i=>by simpa only [changed i i.property,sub_eq_add_neg] using w i⟩
      · rintro ⟨a,b⟩ i
        by_cases hi:zone i=r
        · simpa only [changed i hi,sub_eq_add_neg] using b ⟨i,hi⟩
        · simpa only [unchanged i hi] using a ⟨i,hi⟩
    have H:=KiwiLean.R007.Gaussian.gaussian_block_bridge G m cen pos
      (fun i:{i//zone i≠r}=>t i) (fun i:{i//zone i=r}=>t i) (fun i=>k i-d r i) (fun i=>k i)
      (fun i=>hk i (by simpa only [i.property] using rn)) (δ:=0) pp.le (he r rn).1 (he r rn).2 (floor r rn)
    change p^(e r)*P.real (A∩B 0)≤P.real (A∩B (e r*(-1)+(1-e r)*0)) at H
    simpa only [old,new,mul_neg_one,mul_zero,add_zero,rpow_def_of_pos pp] using H
  have iter(r:ℕ)(hr:r≤n):exp (log p*(∑j∈range r,e j))*P.real (E 0)≤P.real (E r):=by
    induction r with
    | zero=>simp
    | succ r ih=>
      have t:=mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos (log p*e r)).le
      rw [←mul_assoc,←exp_add] at t
      rw [sum_range_succ,mul_add,add_comm]
      exact t.trans (step r (by omega))
  simpa only [E,d,Nat.not_lt_zero,ite_false,sub_zero] using iter n le_rfl
#print axioms finite_tighten
end KiwiLean.R033
