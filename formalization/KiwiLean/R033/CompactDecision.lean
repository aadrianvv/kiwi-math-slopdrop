import KiwiLean.R033.FiniteKacWitness
import KiwiLean.R033.SignedCompactBudget
/-! An actual strict positivity decision can change on a compact disk only
if the finite prefix nearly grazes zero, or if the true disk truncation
error is large. The statement remains valid for coefficient atoms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

theorem finite_kac_at_prefix (u:ℕ→ℝ)(m:ℕ)(x:ℝ):
    finiteKac m (fun j:Fin m=>u j.val) x=(kac m u).eval x:=by
  unfold finiteKac
  rw [kac_eval,Fin.sum_univ_eq_sum_range (fun j=>u j*x^j) m]

theorem changed_compact_sign {d m:ℕ}(md:m≤d)(u:ℕ→ℝ)(I:Set ℝ)
    {r δ:ℝ}(p:0<δ)(rad:∀x∈I,|x|≤r)
    (changed:¬((∀x∈I,0<(kac d u).eval x)↔∀x∈I,0<(kac m u).eval x)):
    δ≤compactRemainder u m d r ∨ (fun j:Fin m=>u j.val)∈kacNear m I δ:=by
  by_cases b:δ≤compactRemainder u m d r
  · exact Or.inl b
  right
  have B(x:ℝ)(hx:x∈I):|(kac d u).eval x-(kac m u).eval x|<δ:=(compact_remainder_osc u md (rad x hx)).trans_lt (not_le.mp b)
  change (∀x∈I,-δ≤finiteKac m (fun j:Fin m=>u j.val) x)∧∃x∈I,finiteKac m (fun j:Fin m=>u j.val) x≤δ
  simp only [finite_kac_at_prefix]
  by_cases s:∀x∈I,0<(kac m u).eval x
  · have hs:¬∀x∈I,0<(kac d u).eval x:=fun h=>changed ⟨fun _=>s,fun _=>h⟩
    push Not at hs
    obtain ⟨x,hx,f⟩:=hs
    exact ⟨fun x hx=>by linarith only [s x hx,p],x,hx,by linarith only [(abs_lt.mp (B x hx)).1,f]⟩
  · have t:∀x∈I,0<(kac d u).eval x:=by
      by_contra ht;exact changed ⟨fun f=>(ht f).elim,fun f=>(s f).elim⟩
    push Not at s
    obtain ⟨x,hx,f⟩:=s
    exact ⟨fun x hx=>by linarith only [(abs_lt.mp (B x hx)).2,t x hx],x,hx,f.trans p.le⟩

theorem conditional_markov_real {Y:Type*}[MeasurableSpace Y](V:Measure Y)[IsFiniteMeasure V]
    {A:Set Y}(ma:MeasurableSet A){f:Y→ℝ}(nf:∀y,0≤f y)(I:Integrable f V){δ:ℝ}(p:0<δ):
    V.real (A∩{y|δ≤f y})/V.real A≤((∫y in A,f y ∂V)/V.real A)/δ:=by
  have H:=mul_meas_ge_le_integral_of_nonneg (μ:=V.restrict A) (f:=f) (ae_of_all _ nf) I.integrableOn δ
  rw [measureReal_restrict_apply' ma,inter_comm] at H
  apply (le_div_iff₀ p).mpr
  calc _ = (δ*V.real (A∩{y|δ≤f y}))/V.real A:=by ring
       _ ≤ _:=div_le_div_of_nonneg_right H measureReal_nonneg

theorem compact_remainder_integrable {Y:Type*}[MeasurableSpace Y](V:Measure Y)
    (u:ℕ→Y→ℝ)(r:ℝ)(m d:ℕ)(I:∀i,i<d→Integrable (u i) V):
    Integrable (fun y=>compactRemainder (fun j=>u j y) m d r) V:=by
  apply integrable_finsetSum
  intro j hj
  have hj':=mem_range.mp hj
  exact ((I (m+j) (by omega)).abs).mul_const _

#print axioms changed_compact_sign
#print axioms conditional_markov_real
end KiwiLean.R033
