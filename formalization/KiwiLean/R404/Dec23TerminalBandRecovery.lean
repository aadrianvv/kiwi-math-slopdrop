import KiwiLean.R404.Dec23MaximalTerminalReads
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! An everywhere continuous mass-band statistic of finitely many critical
cell weights, indexed by the maximal Boolean terminal reads. No atomlessness
assumption at an area or selection threshold is used. -/
noncomputable section
namespace KiwiLean.R404.TerminalArea
open Finset
open scoped BigOperators Classical
variable {α β:Type*} [Fintype β]

def maximalFamily (A:Finset α)(sig:α→Finset β):Finset (Finset β):=
  univ.powerset.filter fun S=>MaxHits A sig S

theorem maximal_sum_cutoff (A:Finset α)(sig:α→Finset β)(proxy:Finset β→ℝ)(t:ℝ)
    (F:Finset β→ℝ)(off:∀S,proxy S<t→F S=0):
    ∑S∈maximalFamily A sig,F S = ∑S∈readSignatures A sig proxy t,F S:=by
  classical
  have E:readSignatures A sig proxy t=(maximalFamily A sig).filter fun S=>t≤proxy S:=by
    ext s;simp [readSignatures,maximalFamily]
  rw [E,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h:t≤proxy S <;> simp only [h,ite_true,ite_false]
  exact off S (lt_of_not_ge h)

theorem weighted_band_from_boolean_reads (A:Finset α)(sig:α→Finset β)
    (m w:α→ℝ)(P V:Finset β→ℝ)(φ:ℝ→ℝ){e d t ρ L B:ℝ}
    (e0:0≤e)(d0:0≤d)(L0:0≤L)(B0:0≤B)(safe:2*e<t)(away:t+e≤ρ)
    (zero:∀r:ℝ,r≤ρ→φ r=0)(bounded:∀r:ℝ,|φ r|≤B)
    (lip:∀r s:ℝ,|φ r-φ s|≤L*|r-s|)
    (m0:∀a∈A,0≤m a)(w0:∀a∈A,0≤w a)
    (cm:∀a∈A,|m a-P (sig a)|≤e)(cw:∀a∈A,|w a-V (sig a)|≤d)
    (shadow:∀a∈A,∀b∈A,a≠b→sig a⊆sig b→m a≤e):
    |(∑a∈A,w a*φ (m a))-(∑S∈maximalFamily A sig,V S*φ (P S))|≤
      (∑a∈A,w a)*(L*e)+(∑a∈A,m a)/(t-e)*(d*B):=by
  classical
  let G:=A.filter fun a=>t≤P (sig a)
  have cut:(∑a∈A,w a*φ (m a))=∑a∈G,w a*φ (m a):=by
    rw [show G=A.filter fun a=>t≤P (sig a) from rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h:t≤P (sig a) <;> simp only [h,ite_true,ite_false]
    rw [zero _ (by linarith only [(abs_le.mp (cm a ha)).2,lt_of_not_ge h,away]),mul_zero]
  have read: (∑S∈maximalFamily A sig,V S*φ (P S))=∑a∈G,V (sig a)*φ (P (sig a)):=by
    exact (maximal_sum_cutoff A sig P t _ (fun S h=>by
      rw [zero _ (by linarith only [h,away,e0]),mul_zero])).trans
      (sum_from_terminal_reads A sig m P safe cm shadow (fun S=>V S*φ (P S))).symm
  have sub:G⊆A:=Finset.filter_subset _ _
  have gap:0<t-e:=by linarith only [safe,e0]
  have nbound:(G.card:ℝ)≤(∑a∈A,m a)/(t-e):=by
    apply (le_div_iff₀ gap).mpr
    calc (G.card:ℝ)*(t-e) = ∑a∈G,(t-e):=by simp [mul_sub]
         _ ≤ ∑a∈G,m a:=Finset.sum_le_sum (fun a ha=>by
           have h:t≤P (sig a):=(Finset.mem_filter.mp ha).2
           linarith only [(abs_le.mp (cm a (sub ha))).1,h])
         _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg sub (fun a ha _=>m0 a ha)
  have one (a:α)(ha:a∈G):
      |w a*φ (m a)-V (sig a)*φ (P (sig a))|≤w a*(L*e)+d*B:=by
    have H:=w0 a (sub ha)
    calc _ = |w a*(φ (m a)-φ (P (sig a)))+(w a-V (sig a))*φ (P (sig a))|:=by congr 1;ring
         _ ≤ _:=abs_add_le _ _
         _ ≤ _:=by
           rw [abs_mul,abs_mul,abs_of_nonneg H]
           exact add_le_add (mul_le_mul_of_nonneg_left ((lip _ _).trans (mul_le_mul_of_nonneg_left (cm a (sub ha)) L0)) H)
             (mul_le_mul (cw a (sub ha)) (bounded _) (abs_nonneg _) d0)
  rw [cut,read,←Finset.sum_sub_distrib]
  calc _ ≤ ∑a∈G,|w a*φ (m a)-V (sig a)*φ (P (sig a))|:=Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑a∈G,(w a*(L*e)+d*B):=Finset.sum_le_sum one
       _ = (∑a∈G,w a)*(L*e)+(G.card:ℝ)*(d*B):=by rw [Finset.sum_add_distrib,Finset.sum_mul];simp
       _ ≤ _:=add_le_add (mul_le_mul_of_nonneg_right
         (Finset.sum_le_sum_of_subset_of_nonneg sub (fun a ha _=>w0 a ha)) (mul_nonneg L0 e0))
          (mul_le_mul_of_nonneg_right nbound (mul_nonneg d0 B0))

#print axioms maximal_sum_cutoff
#print axioms weighted_band_from_boolean_reads
end KiwiLean.R404.TerminalArea
end
